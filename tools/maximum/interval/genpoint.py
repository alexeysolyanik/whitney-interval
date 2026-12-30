"""Generate the P and S entries of the small grid directly from orders.json."""
from pathlib import Path
from math import comb,lcm,prod,factorial
from fractions import Fraction
import json,sys

def inputs(source):
    table={}
    for q,name in [('P','b_pair.txt'),('S','asingle'),('R','b_rem.txt')]:
        for row in (source/name).read_text().splitlines():
            n,k,m,B,t=map(int,row.split())
            assert t==1000000
            table[q,n,k,m]=B
    return table,json.loads((source/'orders.json').read_text())

def word(w,i,j=0,k=0,r=0,mode=0):
    assert all(0<=x<1024 for x in (i,j,k,r))
    return i+(j<<10)+(k<<20)+(r<<30)+(mode<<40)+((w<0)<<41)+(abs(w)<<42)

def leading(n,m,k,den,terms):
    D=lcm(*range(1,n+1))
    R=den*D
    W=[]
    v=[0]*(3+n*m)
    v[1]=R
    scale=factorial(n)*m**n
    cost=0
    for w,*index in terms:
        if len(index)==2:
            a,h=index
            b,s=a+1,h
        else:
            p,d,h=index
            a,b,s=p-d*h,p-d*(h+1),h+1
        W.append(word(-w,a,h,b,s,1))
        cost+=abs(w)*D*scale
        for j in range(n+1):
            t=w*D*(-1)**j*comb(n,j)
            x=a+j*h
            y=b+j*s
            assert 0<=x<=n*m and 0<=y<=n*m
            if x==y:
                assert x==k or x==0
                v[int(x==k)]+=t
            else:
                assert t%(y-x)==0
                v[2+x]-=t//(y-x)
                v[2+y]+=t//(y-x)
    return W,v,R,D,cost,scale

def cleared(W,v,n,m,cost,scale):
    for i,t in enumerate(v):
        if not t:continue
        p=i-2
        price=scale if i<2 else p*abs(prod(j*m-p for j in range(1,n+1)))
        if not price and i>=2:
            assert p%m==0
        W.append(word(t,i))
        cost+=abs(t)*price
    return cost

def pair(q,n,m,k,den,terms,B):
    W,v,R,D,cost,scale=leading(n,m,k,den,terms)
    mid=(n+1)//2
    phi=prod(Fraction(m*j-k,m*j) for j in range(1,n+1) if j!=mid)
    X=int(R*phi) if q=='P' else 0
    v[0]-=X
    cost=cleared(W,v,n,m,cost,scale)
    assert cost*10**6<=scale*(R*B+10**6*X)
    decl=q+str(n)+'_'+str(k)
    title='IntervalPoint'+decl
    w='data'+decl
    out='import WhitneyLean\nimport WhitneyWork.IntervalPairTest\nnamespace Whitney.Maximum.Flow.Node\nopen Whitney.Kryakin\n'
    out+='set_option maxHeartbeats 0\nset_option maxRecDepth 30000\n'
    out+=f'private def {w} : List ℕ := ['+','.join(map(hex,W))+']\n'
    out+=f'private theorem bill{decl} : check {n} {m} {k} {D} {R} {X} {B} {w} = true := by decide +kernel\n'
    if q=='P':
        out+=f'theorem point{decl} : Site {n} ({k}/{m}) ({B}/1000000) :=\n  check_pair bill{decl} (by decide +kernel)\n'
    else:
        out+=f'theorem point{decl} {{f : ℝ → ℝ}} (H : Normalized {n} f) : |f ({k}/{m})| ≤ {B}/1000000 :=\n  check_single bill{decl} H\n'
    out+='end Whitney.Maximum.Flow.Node\n'
    return title,out,decl

def make(source,folder):
    table,records=inputs(source)
    mods=[]
    for q,n,m,k,den,terms in records:
        if q=='R':continue
        title,out,decl=pair(q,n,m,k,den,terms,table[q,n,k,m])
        (folder/(title+'.lean')).write_text(out)
        mods.append(title)
    assert len(mods)==len(set(mods))==23
    (folder/'IntervalPoints.lean').write_text('import WhitneyLean\n'+''.join('import WhitneyWork.'+v+'\n' for v in sorted(mods)))
    print('P and S bounds',len(mods))

if __name__=='__main__':make(Path(sys.argv[1]),Path('WhitneyWork'))

