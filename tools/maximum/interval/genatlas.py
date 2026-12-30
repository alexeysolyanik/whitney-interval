from pathlib import Path
from fractions import Fraction as Q
import gzip,json
import sys
src=Path(sys.argv[1]) if len(sys.argv)>1 else Path('pack/Upper/sums.jsonl.gz')
regions=[]
for line in gzip.open(src,'rb'):
    label,coords=json.loads(line.split(b'],',1)[0]+b']]')
    regions.append((label,tuple(map(Q,coords))))
tri=[(q,i) for i,(l,q) in enumerate(regions) if l.startswith('T')]
rects=[(q,i) for i,(l,q) in enumerate(regions) if l[0] in 'KNR']
edge=Q(1,1821)
high=Q(1,3)
assert [i for _,i in tri]==list(range(1,34))
assert [i for _,i in rects]==list(range(34,6454))

boxes=[b for l,b in regions]
seen=[]
def split_tree(a,b,c,d,items,depth=0):
    b=min(b,d)
    c=max(a,c)
    for i in items:
        p,q,r,s=boxes[i]
        if p<=a and b<=q and r<=c and d<=s:
            seen.append((i,depth))
            return i
    best=None
    for axis,(l,h) in enumerate(((a,b),(c,d))):
        starts=[];ends=[]
        for i in items:
            starts.append(boxes[i][axis*2])
            ends.append(boxes[i][axis*2+1])
        starts.sort();ends.sort()
        import bisect
        for t in sorted(set(starts+ends)):
            if l<t<h:
                left=bisect.bisect_left(starts,t)
                right=len(items)-bisect.bisect_right(ends,t)
                score=(3*(left+right)+max(left,right),max(left,right),axis,t)
                if best is None or score<best: best=score
    assert best is not None, (a,b,c,d,items)
    _,_,axis,t=best
    def part(v,x,y,z):
        cand=[]
        for i in items:
            p,q,r,s=boxes[i]
            if p<min(x,z) and q>v and r<z and s>max(v,y):cand.append(i)
        return split_tree(v,x,y,z,cand,depth+1)
    if axis==0:return ('v',t,part(a,t,c,d),part(t,b,c,d))
    return ('h',t,part(a,b,c,t),part(a,b,t,d))

tree=split_tree(edge,high,edge,high,[i for _,i in rects])
def triangles(lo,hi):
    if lo+1==hi:return lo
    k=(lo+hi)//2
    return ('h',boxes[k][0],triangles(lo,k),triangles(k,hi))
def rat(q):
    assert 0<=q.numerator<1<<48 and q.denominator<=1<<48
    return (q.numerator<<48)+(q.denominator-1)
def pack(qs):
    if len(qs)==2:qs=(0,0,*qs)
    return sum(rat(x)<<(96*i) for i,x in enumerate(qs))
def lookup(v):
    size=64
    bits=384
    vals=[sum(int(x)<<(bits*i) for i,x in enumerate(v[j:j+size])) for j in range(0,len(v),size)]
    def val(a,b):
        if a+1==b:return hex(vals[a])
        m=(a+b)//2
        return '(Bool.rec '+val(m,b)+' '+val(a,m)+' (Nat.ble s '+str(m-1)+'))'
    return ('def book (i : ℕ) : ℕ :=\n  let s := i/64\n  let d : ℕ := '+val(0,len(vals))+
            f'\n  (d >>> ({bits}*(i%{size}))) % {1<<bits}\n\n')
def name(t):
    if isinstance(t,int):return f'(.leaf {t})'
    axis,v,l,r=t
    op={'v':'vertical','h':'horizontal'}[axis]
    s=f'(.{op} {rat(v)} {name(l)} {name(r)})'
    if len(s)<3400:return s
    ref='part'+str(len(parts))
    parts.append('def '+ref+' : Tree := '+s+'\n')
    return ref
parts=[]
s=name(triangles(1,34))
t=name(tree)
text="""import WhitneyLean
import WhitneyWork.IntervalRegions

/-! The book of 6,454 closed regions and two binary subdivisions. -/
namespace Whitney.Successive.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 20000
"""+lookup([pack(q) for _,q in regions])+'\n'.join(parts)+f"""
def top : Tree := {s}
def bottom : Tree := {t}

theorem complete : Complete book := by
  apply full (s := top) (t := bottom)
  · decide +kernel
  · decide +kernel
  · decide +kernel
end Whitney.Successive.Atlas
"""
Path('WhitneyWork/IntervalAtlas.lean').write_text(text)
print('Lower triangle, leaves and distinct rectangles',len(seen),len(set(i for i,d in seen)))

