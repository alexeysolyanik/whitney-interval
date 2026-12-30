from pathlib import Path
from fractions import Fraction as Q
import gzip,json,sys
def codes(x,m):
    points=[(0,0,0),(m,0,0),(0,-m,m),(0,0,m)]
    ids={q:i for i,q in enumerate(points)}
    coeff=[0]*4
    words=[]
    for a,b,c,d,e,f,w in x:
        pts=[(a+j*d,b+j*e,c+j*f) for j in range(4)]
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
        words.append(z+(w<<50))
    cost=sum(w>>50 for w in words)
    revenue=coeff[0]-coeff[1]+coeff[2]-coeff[3]-sum(abs(v) for v in coeff[4:])
    for i,c in enumerate(coeff):
        if c:words.append((abs(c)<<50)+((1 if c<0 else 2)<<48)+i)
    assert cost*10**15<revenue*643563680620671
    assert len(points)<4096
    assert all(w<1<<96 for w in words)
    return points,words
def words_str(words):
    s='[]'
    while words:
        off=(len(words)-1)//128*128
        c=sum(w<<(96*i) for i,w in enumerate(words[off:]))
        s=f'(readWords {len(words)-off} {hex(c)} {s})'
        words=words[:off]
    return s
head="""import WhitneyLean
import WhitneyWork.IntervalBalance
namespace Whitney.Successive.Sums
set_option maxHeartbeats 0
set_option maxRecDepth 20000
"""

def rat(x):
    assert x.numerator<1<<48 and x.denominator<=1<<48
    return (x.numerator<<48)+x.denominator-1
def pack(xs):
    k=max(x.bit_length() for x in xs)
    step=128
    vals=[sum(x<<(k*i) for i,x in enumerate(xs[j:j+step])) for j in range(0,len(xs),step)]
    def emit(a,b):
        if a+1==b:return hex(vals[a])
        n=(a+b)//2
        return '(Bool.rec '+emit(n,b)+' '+emit(a,n)+' (Nat.ble (i/128) '+str(n-1)+'))'
    return 'fun i => (('+emit(0,len(vals))+' : ℕ) >>> ('+str(k)+'*(i%128))) % '+str(1<<k)
def grid(points,m,p,q):
    import math
    n=math.lcm(p.denominator,q.denominator)
    u,v=int(p*n),int(q*n)
    xs=[a*u+b*(n-v)+c*n for a,b,c in points]
    assert xs[3]==m*n and min(xs)>=0 and max(xs)<=xs[3]
    return pack(xs)
def section(i,record):
    label,c,m,x=record
    c=tuple(map(Q,c))
    points,ws=codes(x,m)
    txt=f'\n/- {label}, {len(x)} differences. -/\nprivate def ws{i} : List ℕ := '+words_str(ws)+'\n'
    if len(c)==4:
        a,b,d,e=c
        u,v=1-e,1-d
        verts=[(a,u),(b,u),(a,v),(b,v)]
        target=f'Box {rat(a)} {rat(b)} {rat(u)} {rat(v)}'
        method='box_check'
        init=''
    else:
        a,b=c
        u,v=2/(3*b),2/(3*a)
        verts=[(0,0),(u,Q(2,3)),(v,Q(2,3))]
        target=f'Wedge {rat(a)} {rat(b)}'
        method='wedge_check'
        init=f'{rat(u)} {rat(v)} '
    inputs=''
    for j,(p,q) in enumerate(verts):
        txt+=f'private def v{i}_{j} : Grid := '+grid(points,m,p,q)+'\n'
        inputs+=f' v{i}_{j}'
    txt+=f'theorem block{i} : {target} := by\n  apply {method} ws{i} {init}{inputs}\n'
    if len(c)==2:txt+='  · norm_num [Atlas.val,Atlas.num,Atlas.den]\n'*4
    txt+='  · decide +kernel\n'*(len(verts)+1)
    return txt
def combine(a,b):
    if b==a+1:return 'block'+str(a)
    m=(a+b)//2
    return '(Wedge.merge '+combine(a,m)+' '+combine(m,b)+' (by decide +kernel))'
def main():
    source=Path(sys.argv[1]) if len(sys.argv)>1 else Path('pack/Upper/sums.jsonl.gz')
    data=gzip.open(source,'rb')
    txt=head.replace('IntervalBalance','IntervalVertices')
    for i in range(34):
        rec=json.loads(next(data))
        txt+=section(i,rec)
    txt+='\ntheorem wholeWedge : Wedge Atlas.lowRatio Atlas.highRatio :=\n  '+combine(1,34)+'\n'
    txt+='end Whitney.Successive.Sums\n'
    Path('WhitneyWork/IntervalFlanks.lean').write_text(txt)
if __name__=='__main__':main()

