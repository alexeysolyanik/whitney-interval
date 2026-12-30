from pathlib import Path
import math,collections,random,bisect
out=Path('WhitneyWork')
data={int(k):int(v) for k,v in (line.split() for line in open('sparse.txt'))}
B=10000000000
order=sorted(data,key=lambda x:-abs(data[x]))
n=len(data)
p=4093
R=16384
tmp=collections.defaultdict(list)
for i,x in enumerate(order):tmp[x%p].append((i,x))
for q in range(1000000007,1000010000,2):
 if all(len({x%q%R for _,x in a})==len(a) for a in tmp.values()): break
print(n,p,q)
slots=[n]*R; offsets=[0]*p
for b,arr in sorted(tmp.items(),key=lambda z:-len(z[1])):
 keys=[x%q%R for i,x in arr]
 for shift in range(R):
    if all(slots[(k+shift)%R]==n for k in keys):break
 else:raise Exception('hash')
 offsets[b]=shift
 for i,x in arr: slots[(x%q+shift)%R]=i
assert all(slots[(x%q+offsets[x%p])%R]==i for i,x in enumerate(order))
seq=[-abs(data[x]) for x in order]
cuts=[bisect.bisect_left(seq,-((B-3*(-a))//5)) if -a*8>B else 0 for a in seq]
raw=[(k<<48)+data[k]+B for k in order]
assert all(x<1<<112 for x in raw)
def pack(name,v,bits,l=256):
 l={'entries':384,'slots':2048,'delta':2048,'cut':1024}[name]
 vals=[sum(int(x)<<(bits*i) for i,x in enumerate(v[j:j+l])) for j in range(0,len(v),l)]
 assert all(0<=x<1<<bits for x in v)
 def tree(a,b):
    if a+1==b:return hex(vals[a])
    m=(a+b)//2
    return '(Bool.rec '+tree(m,b)+' '+tree(a,m)+' (Nat.ble s '+str(m-1)+'))'
 header=f'def {name} (i : ℕ) : ℕ :=\n'
 if len(vals)>1:header+=f'  let s := i/{l}\n'
 return header+'  let d : ℕ := '+tree(0,len(vals))+f'\n  (d >>> ({bits}*(i%{l}))) % {1<<bits}\n\n'
head="""import WhitneyLean
import WhitneyWork.IntervalGrid
namespace Whitney.Maximum.Lower
set_option maxHeartbeats 0
set_option maxRecDepth 20000
"""
s=head+pack('entries',raw,112)+pack('slots',slots,16)+pack('delta',offsets,16)+pack('cut',cuts[:sum(i>0 for i in cuts)],16)
s+=f"""def indexOfKey (x : ℕ) : ℕ := slots ((x % {q} + delta (x % {p})) % {R})

def sample : Data := ⟨{B}, {n}, entries, indexOfKey, cut⟩
end Whitney.Maximum.Lower
"""
(out/'IntervalData.lean').write_text(s)
k=sum(1 for c in cuts if c>0)
assert k<n
print('cuts',k,sum(cuts)-k*(k-1)//2,cuts[:15],max(offsets))
print('anchors',data[0],data[483729408],(data[0]-data[483729408])/(2*B))
assert data[0]-data[483729408]>12851200000
assert all(x%6==0 and 0<=x<2**61 and (3 if x else 1)*abs(y)<=B for x,y in data.items())
def join(lst):
 assert lst
 if len(lst)==1:return lst[0]
 m=len(lst)//2
 return '(Data.Span.join '+join(lst[:m])+' '+join(lst[m:])+')'
head=head.replace('IntervalGrid','IntervalData')
end='end Whitney.Maximum.Lower\n'
def emitfield(tag,rows,prefix,finalty):
 s=head
 names=[]
 for i,statement in enumerate(rows):
    name=f'{tag}_{i}'
    s+=f'theorem {name} : '+statement+'\n'
    names.append(name)
 s+=f'theorem {tag}_all : {finalty} :=\n  {join(names)}\n'
 (out/f'Interval{prefix}.lean').write_text(s+end)
S=192
rows=[f'sample.ordered {j} {min(j+S,n)} := by exact Data.saneBatch sample {j} {min(S,n-j)} (by decide +kernel)' for j in range(0,n,S)]
emitfield('sane',rows,'Order',f'sample.ordered 0 {n}')
chunks=[]
for i in range(k):
 for j in range(i,cuts[i],S):
    b=min(j+S,cuts[i])
    chunks.append((i,j,b))
    # Every subtraction in Nat used for an invalid start simply tests a legal progression from zero.
    for y in order[j:b]:
        x,z=sorted([order[i],y])
        d=z-x
        for a,h in [(x,d),(max(0,x-d),d),(max(0,x-2*d),d),(x,d//2),(max(0,x-d//2),d//2),(x,d//3)]:
            val=sum(m*data.get(a+h*r,0) for r,m in enumerate([1,-3,3,-1]))
            assert abs(val)<=B,(a,h,val,i,j)
print('checked',len(chunks),'blocks')
names=[[] for i in range(k)]
modules=[]
for m,r in enumerate(range(0,len(chunks),34)):
 s=head
 for i,j,b in chunks[r:r+34]:
    ident=f'pair_{i}_{j}'
    s+=f'theorem {ident} : sample.region {i} {j} {b} := Data.interval sample {i} {j} {b-j} (by decide +kernel)\n'
    names[i].append(ident)
 base='IntervalPairs%03d'%m
 (out/(base+'.lean')).write_text(s+end)
 modules.append(base)
header='import WhitneyLean\nimport WhitneyWork.IntervalSample\nimport WhitneyWork.IntervalOrder\n'+''.join(f'import WhitneyWork.{m}\n' for m in modules)+'open scoped ENNReal\nnoncomputable section\n'+head[head.index('namespace'):]
s=header
for i in range(k):
 s+=f'theorem line_{i} : Data.Span sample.Cover {i} {i+1} := by\n  apply Data.Span.one\n  exact Data.toCover sample {i} {cuts[i]} {join(names[i])} (by decide +kernel)\n'
s+=f'''theorem verified : sample.valid := by
  refine ⟨sane_all,{k},by decide +kernel,by decide +kernel,?_⟩
  exact {join(['line_'+str(i) for i in range(k)])}

theorem sample_bound : ENNReal.ofReal ({data[0]-data[483729408]} / {2*B}) ≤ W 3 := by
  have H := Data.make_sample verified (by decide +kernel)
  have he := H.lower (m := 483729408) (by decide)
  have hz : sample.Z 0 = {data[0]} := by decide +kernel
  have hm : sample.Z 483729408 = {data[483729408]} := by decide +kernel
  have hb : sample.B = {B} := rfl
  rw [Data.sample_eq le_rfl, Data.sample_eq (by decide : (0:ℤ) ≤ 483729408),hb,
    show (0:ℤ).toNat = 0 by rfl,show (483729408:ℤ).toNat = 483729408 by rfl,hz,hm] at he
  norm_num at he ⊢
  exact he.trans (WStar_le_W 3)

theorem lower_bound : ENNReal.ofReal (64256/100000) < W 3 :=
  lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) sample_bound

'''
(out/'IntervalLower.lean').write_text(s+end)
print(len(modules),'Lean verification modules')

