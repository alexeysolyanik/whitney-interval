"""Reproduce the 41 remainder certificates of Appendix A."""
from genpoint import *
def jet(n,k,v):
    a,b,d=1,0,1
    for j in range(1,n+1):
        if j==(n+1)//2:continue
        c=j*v-k
        a,b,d=a*c,a*v+b*c,d*j*v
    return b,d

def phi(n,k,v):
    return prod(Fraction(j*v-k,j*v) for j in range(1,n+1) if j!=(n+1)//2)

def details(n,k,m,W):
    out=[]
    E=0
    for h in range(k,m):
        M=int((phi(n,k,h+1)-phi(n,k,h))*W)
        w=0
        for j in range(64):
            i=64*h+j
            a,b=jet(n,k*64,i)
            c,d=jet(n,k*64,i+1)
            lo=W*k*4096*a//(b*(i+1)**2)
            hi=-((-W*k*4096*c)//(d*i*i))
            e=max(M-lo,hi-M)
            assert 0<=e<2**64
            w+=e<<(64*j)
            E+=e
        out.append((M,w))
    return E,out

def data(n,m,k,den,terms,B):
    W,v,R,D,cost,scale=leading(n,m,k,den,terms)
    E,rows=details(n,k,m,den)
    X=int(R*phi(n,k,m))
    v[0]-=X
    for h,(M,_) in enumerate(rows,k):
        v[0]+=D*M
        for j in range(1,n+1):
            t=M*D*(-1)**j*comb(n,j)//j
            v[2+j*h]-=t
            v[2+j*(h+1)]+=t
    cost=cleared(W,v,n,m,cost,scale)
    assert 10**6*(64*cost+scale*(D*E+64))<=64*scale*R*B,(n,k,cost)
    return W,v,R,D,E,rows,X,cost

def sheets(source,folder,proofs=False):
    tabs,records=inputs(source)
    mods=[]
    for q,n,m,k,den,terms in records:
        if q!='R':continue
        B=tabs[q,n,k,m]
        W,v,R,D,E,rows,X,cost=data(n,m,k,den,terms,B)
        decl='R'+str(n)+'_'+str(k)
        base='IntervalErrors'+decl
        pre='namespace Whitney.Maximum.Flow.Node\nset_option maxHeartbeats 0\nset_option maxRecDepth 30000\n'
        part='import WhitneyLean\nimport WhitneyWork.IntervalStrips\n'+pre
        part+=f'def weights{decl} : List (ℕ × ℕ) := ['+','.join('('+str(M)+','+hex(w)+')' for M,w in rows)+']\n'
        part+=f'theorem quadrature{decl} : errors {n} {k} {den} {E} weights{decl} = true := by decide +kernel\n'
        (folder/(base+'.lean')).write_text(part+'end Whitney.Maximum.Flow.Node\n')
        mods.append(base)
        if proofs:
            emit(folder,pre,n,m,k,den,B,base,decl,W,D,E,X,mods)
    (folder/('IntervalRemainders.lean' if proofs else 'IntervalErrors.lean')).write_text('import WhitneyLean\n'+''.join('import WhitneyWork.'+v+'\n' for v in sorted(mods)))
    print('Quadrature sheets',len(mods))
def emit(folder,pre,n,m,k,den,B,base,decl,W,D,E,X,mods):
    title='IntervalPoint'+decl
    w='data'+decl
    out='import WhitneyLean\nimport WhitneyWork.IntervalRemainderTest\nimport WhitneyWork.'+base+'\n'+pre
    out+=f'private def {w} : List ℕ := ['+','.join(map(hex,W))+']\n'
    out+=f'private theorem bill{decl} : testRem {n} {m} {k} {D} {den} {X} {E} {B} weights{decl} {w} = true := by decide +kernel\n'
    out+=f'theorem point{decl} : RSite {n} ({k}/{m}) ({B}/1000000) :=\n  remainder_node bill{decl} quadrature{decl}\n'
    out+='end Whitney.Maximum.Flow.Node\n'
    (folder/(title+'.lean')).write_text(out)
    mods.append(title)

if __name__=='__main__':
    source=Path(sys.argv[1])
    sheets(source,Path('WhitneyWork'))
    sheets(source,Path('WhitneyWork'),True)

