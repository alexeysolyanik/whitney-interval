"""Reproduce the pointwise gains for the rounded upper bound.
Run from the Lean project, passing the path of the Upper folder.
All comparisons use integers or fractions and the five rounds are separate.
"""
from genface import *
from collections import Counter
import math,bisect
def fmtbox(box,d):
    a,b,c,e,z,y=box
    return (d<<576)+sum(rat(v)<<(96*i) for i,v in enumerate([a,b,1-e,1-c,z,y]))
def words(ws):
    if all(w<1<<96 for w in ws):
        return words_str(ws)
    return '['+','.join(map(hex,ws))+']'

def body(box,m,rows,aux,claims,resolve):
    used={q:(seq,v) for _,seq,q,v in claims}
    points=[(0,0,0,0),(m,0,0,0),(0,-m,m,0),(0,0,m,0),(0,0,0,m)]
    ids={q:i for i,q in enumerate(points)}
    coeff=[0]*5
    lines=[]
    for args in rows:
        a,b,c,y,u,v,r,s,w=args if aux else [*args[:3],0,*args[3:6],0,args[-1]]
        pts=[(a+j*u,b+j*v,c+j*r,y+j*s) for j in range(4)]
        if w<0:w=-w;pts=pts[::-1]
        z=0
        for j,q in enumerate(pts):
            if q not in ids:
                ids[q]=len(points)
                points.append(q)
                coeff.append(0)
            k=ids[q]
            coeff[k]+=[1,-3,3,-1][j]*w
            z+=k<<(12*j)
        lines.append(z+(w<<50))
    cost=sum(w>>50 for w in lines)
    beta=-coeff[4]
    revenue=coeff[0]-coeff[1]+coeff[2]-coeff[3]+beta-sum(abs(v) for v in coeff[5:])
    assert beta>=0 and (beta>0)==aux and revenue>=0
    pay=[];proofs=[];earn=0
    for i,c in enumerate(coeff):
        if not c or i==4:continue
        point=points[i] if aux else points[i][:3]
        if point in used:
            seq,v=used[point]
            assert c==v
            arg,proof=resolve(seq)
            assert abs(c)<1<<51
            pay.append(i+((1 if c<0 else 0)<<12)+(abs(c)<<13)+(arg<<64))
            earn+=(arg>>576)*abs(c)
            proofs.append(proof)
        else:
            lines.append((abs(c)<<50)+((1 if c<0 else 2)<<48)+i)
    assert len(pay)==len(claims)
    assert len(points)<4096
    return points,lines,pay,proofs,beta,cost,revenue,earn
def grid4(points,m,p,q,y):
    n=math.lcm(p.denominator,q.denominator,y.denominator)
    u,v,z=int(p*n),int(q*n),int(y*n)
    xs=[a*u+b*(n-v)+c*n+d*z for a,b,c,d in points]
    assert xs[3]==m*n and min(xs)>=0 and max(xs)<=xs[3]
    return pack(xs)

def chain(kind,seq):
    s=kind+'.empty'
    for k in seq[::-1]:s=f'({kind}.cons {k} {s})'
    return s
class Facts:
    def __init__(self,out):
        self.out=out
        self.extended={}
        self.count=0
        self.extra=''
    def original(self,i):
        return fmtbox(*self.out[i][:2])
    def resolve(self,idx):
        if len(idx)==1:
            return self.original(idx[0]),f'gain{idx[0]}'
        if idx in self.extended:return self.extended[idx]
        boxes=[self.out[i][0] for i in idx]
        a=max(q[0] for q in boxes)
        b=min(q[1] for q in boxes)
        c=max(q[2] for q in boxes)
        d=min(q[3] for q in boxes)
        lo=boxes[0][4];hi=boxes[-1][5]
        assert a<=b and c<=d
        assert all(x[5]>=y[4] for x,y in zip(boxes,boxes[1:]))
        price=min(self.out[i][1] for i in idx)
        target=fmtbox((a,b,c,d,lo,hi),price)
        title='union'+str(self.count)
        self.count+=1
        self.extended[idx]=(target,title)
        first=idx[0]
        codes=','.join(hex(self.original(i)) for i in idx[1:])
        cert=chain('proved',[f'gain{i}' for i in idx[1:]])
        self.extra+=f'theorem {title} : Fact {hex(target)} :=\n  Rounded.join (a := {hex(self.original(first))}) [{codes}]\n    {cert} (by decide +kernel) gain{first}\n'
        return target,title
    def article(self,i,record,aux,lookup):
        if aux:
            j,name,b,m,rows=record
            box,d,claims=self.out[i]
            assert tuple(map(Q,b))==box
            tag='c'+str(i)
        else:
            name,b,m,rows=record
            box=(*map(Q,b),Q(0),Q(0))
            tag='z'+str(i)
            claims=lookup[i]
            d=0
        pts,raw,pay,cert,beta,B,L,H=body(box,m,rows,aux,claims,self.resolve)
        assert B*10**12+beta*d<L*643570000000+H
        a,b,c,e,k,l=box;u,v=1-e,1-c
        txt=f'\n/- {name}. -/\nprivate def ws{tag} : List ℕ := '+words(raw)+'\n'
        txt+=f'private def cs{tag} : List ℕ := ['+','.join(map(hex,pay))+']\n'
        goal=''
        for t,y in enumerate([k,l] if aux else [k]):
            inputs=[]
            for j,(p,q) in enumerate([(a,u),(b,u),(a,v),(b,v)]):
                gridName=f'v{tag}_{t}_{j}'
                txt+=f'private def {gridName} : Grid := '+grid4(pts,m,p,q,y)+'\n'
                inputs.append(gridName)
            goal+='  · apply face '+' '.join(inputs)+'\n'+'    · decide +kernel\n'*4
        txt+=self.extra
        self.extra=''
        if aux:
            txt+=f'theorem gain{i} : Fact {hex(self.original(i))} := by\n  apply establish ws{tag} cs{tag} {beta}\n'
        else:
            txt+=f'theorem block{i} : Enclosure {rat(a)} {rat(b)} {rat(u)} {rat(v)} := by\n  apply Rounded.close ws{tag} cs{tag}\n'
        txt+='  · exact '+chain('Gains',cert)+'\n  · decide +kernel\n'+goal
        return txt
def create(src,folder,out,final):
    groups=[]
    a=Facts(out)
    modules=[]
    names=[]
    for stage in range(1,7):
        texts=[];size=0
        def flush():
            nonlocal size
            if texts:
                title='IntervalReward%03d'%len(modules)
                txt='import WhitneyLean\n'+''.join('import WhitneyWork.'+v+'\n' for v in names)
                txt+='namespace Whitney.Successive.Sums.Rounded\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\n'
                txt+=''.join(texts)+'end Whitney.Successive.Sums.Rounded\n'
                (folder/(title+'.lean')).write_text(txt)
                texts.clear();size=0
                a.extended.clear()
                modules.append(title)
        target=src/('auxiliary.jsonl.gz' if stage<6 else 'sums.jsonl.gz')
        for i,l in enumerate(gzip.open(target,'rb')):
            if stage<6:
                if i not in out:continue
                rec=json.loads(l)
                if rec[0]!=stage:continue
            else:
                if i not in final:continue
                rec=json.loads(l)
            if texts and size+len(rec[-1])>7500:flush()
            names=['IntervalJoin'] if stage==1 else list(groups[-1])
            texts.append(a.article(i,rec,stage<6,final))
            size+=len(rec[-1])
        flush()
        groups.append(modules[sum(map(len,groups)):])
        print('Stage',stage,len(groups[-1]),'modules,',a.count,'unions',flush=True)
    return groups
def compute(src,folder):
    from collections import defaultdict
    sys.path.insert(0,str(src.resolve()))
    from profiles import expand,hull
    meta=[]
    pi=[]
    for i,l in enumerate(gzip.open(src/'sums.jsonl.gz','rb')):
        if i<34:continue
        label,coords,m,rows=json.loads(l)
        c=Counter();tot=0
        for a,b,k,x,y,z,w in rows:
            c[a,b,k]+=w;c[a+x,b+y,k+z]-=3*w;c[a+2*x,b+2*y,k+2*z]+=3*w;c[a+3*x,b+3*y,k+3*z]-=w
            tot+=abs(w)
        L=c.pop((0,0,0),0)-c.pop((m,0,0),0)+c.pop((0,-m,m),0)-c.pop((0,0,m),0)-sum(abs(x) for x in c.values())
        cost=Q(tot,L)
        box=tuple(map(Q,coords))
        x=sum(x!=0 for x in c.values())
        peak=max(max(abs(w[-1]) for w in rows),max(map(abs,c.values()),default=0),L)
        cap=int(cost>=Q(643563680620671,10**15)) + int(cost>=Q(64357,100000))
        if cap==2:
            pi.append((i,label,box,m,tot,L,[(k,v) for k,v in c.items() if v]))
        meta.append((i,label,box,cost,len(rows),len(c)+4,x,peak.bit_length(),cap))
    
    P=10**12
    T=P*64357//100000
    facts=[]
    def fits(aa,bb,cc,dd):
        out=[]
        for j,(box,v,uses) in enumerate(facts):
            a,b,c,d,e,f=box
            if a<=aa and bb<=b and c<=cc and dd<=d and v>0:
                out.append((v,j,e,f))
        vals=sorted({Q(0),Q(1)}|{x for v,i,e,f in out for x in (e,f)})
        den=math.lcm(*(x.denominator for x in vals))
        ticks=[int(x*den) for x in vals]
        inv={x:i for i,x in enumerate(vals)}
        data=[(v,i,int(e*den),int(f*den)) for v,i,e,f in out]
        heights=[(0,-1)]*(len(vals)-1)
        for v,i,e,f in out:
            for j in range(inv[e],inv[f]):heights[j]=max(heights[j],(v,i))
        def choose(lo,hi,n):
            h=hi*den;l=lo*den
            a=bisect.bisect_right(ticks,l//n)-1
            b=bisect.bisect_left(ticks,-((-h)//n))
            if a==b:v,i=max(heights[max(0,a-1):a+1])
            elif a+1==b:v,i=heights[a]
            else:
                v,i=min(heights[a:b])
                if v:
                    parts=[]
                    while l<h:
                        r,k=max((t,j) for val,j,s,t in data if s*n<=l<t*n and val>=v)
                        l=r*n
                        parts.append(k)
                    return v,tuple(parts)
            return v,(i,)
        return choose
    def get(box,m,c):
        a,b,u,v=box[:4]
        l=fits(a,b,u,v);r=fits(u,v,a,b)
        n,ends=hull(box if len(box)==6 else (*box,0,1))
        nn=n*m
        uses=[]
        for key,w in c:
            if w==0:continue
            lo,hi=ends(*key) if len(key)==4 else ends(*key,0)
            if w<0:lo,hi=nn-hi,nn-lo
            z,j=(l if w>0 else r)(lo,hi,nn)
            if z>0:uses.append((z*abs(w),j,key,w))
        return sorted(uses,reverse=True)
    def take(uses,req):
        s=0
        if s>req:return []
        for i,rec in enumerate(uses):
            s+=rec[0]
            if s>req:return uses[:i+1]
        return None
    
    other=[]
    for stage in range(1,6):
        batch=[]
        for line in gzip.open(src/'auxiliary.jsonl.gz','rb'):
            j,name,box,m,rows=json.loads(line)
            if j!=stage:continue
            box=tuple(map(Q,box))
            B,L,beta,c=expand(name,box,m,rows)
            uses=get(box,m,list(c.items()))
            v=(L*T+sum(e[0] for e in uses)-B*P-1)//beta
            other.append((j,name,m,len(rows),L,B,beta))
            batch.append((box,v,uses))
        facts.extend(batch)
        print('Round',stage,len(batch),sum(v>0 for _,v,_ in batch),flush=True)
    successes=[]; fails=[]; marked=set();alluse=[]
    for i,label,box,m,B,L,c in pi:
        if L*T>B*P:continue
        cost=B*P-L*T
        uses=get(box,m,c)
        got=take(uses,cost)
        if got is None:
            fails.append((i,label,box, (cost-sum(e[0] for e in uses))/(P*L)))
        else:
            successes.append((i,got))
            alluse.append(len(got))
            marked.update(j for e in got for j in e[1])
    print('Success',len(successes),'fail',len(fails), 'facts',len(marked), 'sum',sum(alluse),'max',max(alluse or [0]),flush=True)
    if fails:print(sorted(fails,key=lambda t:-t[-1])[:1],flush=True)
    while True:
        extra={j for i in marked for e in facts[i][2] for j in e[1]}-marked
        if not extra:break
        marked.update(extra)
    print('Total required',len(marked),'rows',sum(other[i][3] for i in marked),'nonzero',sum(len(facts[i][-1]) for i in marked),flush=True)
    multis={e[1] for l in [facts[i][2] for i in marked]+[x for _,x in successes] for e in l if len(e[1])>1}
    print('Merges',len(multis),Counter(len(t) for t in multis))
    
    costs={i:B*P-L*T for i,l,b,m,B,L,c in pi}
    def trim(bias):
        wanted=defaultdict(int)
        out={}
        def request(uses,req):
            if req<0:return []
            kept=[];income=0
            for e in uses:
                kept.append(e); income+=e[0]
                if income>req:break
            assert income>req
            for pay,seq,xy,w in kept:
                v=(pay//abs(w))
                assert pay==v*abs(w)
                assert v==min(facts[j][1] for j in seq)
                t=(v*(req+1)+income-1)//income
                val=t+(v-t)*bias//100
                for j in seq:wanted[j]=max(wanted[j],val)
            return kept
        final={i:request(u,costs[i]) for i,u in successes}
        for i in reversed(range(len(facts))):
            if not wanted.get(i):continue
            box,amt,uses=facts[i]
            j,name,m,size,L,B,beta=other[i]
            d=wanted[i]
            assert d<=amt
            parts=request(uses,B*P+beta*d-L*T)
            out[i]=(box,d,parts)
        multis={e[1] for l in [x[2] for x in out.values()]+list(final.values()) for e in l if len(e[1])>1}
        print('bias',bias,len(out),'proofs',sum(other[i][3] for i in out),'rows',sum(len(x[2]) for x in out.values()),'side inputs',len(multis),'merges',sum(len(m) for m in multis),max(len(x[2]) for x in out.values()))
        return out,final
    out,final=trim(0)
    print('max bits',max(abs(e[-1]).bit_length() for b,d,x in out.values() for e in x))
    print(Counter(other[j][0] for j in out))
    
    assert not fails
    return create(src,folder,out,final)
if __name__=='__main__':
    source=Path(sys.argv[1]) if len(sys.argv)>1 else Path('pack/Upper')
    compute(source,Path('WhitneyWork'))

