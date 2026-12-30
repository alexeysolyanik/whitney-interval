"""Create complete rational band proofs for orders 9 through 16."""
from pathlib import Path
import sys, os, math
out=Path('WhitneyWork').resolve()
root=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(root))
os.chdir(root)
from verify import Q,Order,strips,check,comb
def frac(q):
    return str(q.numerator) if q.denominator==1 else f'{q.numerator}/{q.denominator}'
def rat(q):return '('+frac(q)+':ℚ)'
def real(q):return '('+rat(q)+':ℝ)'
def ceil(q):
    return Q(math.ceil(q*10**12),10**12)
def build(n):
    o=Order(n)
    v=o.scaled(800)
    bands=[]
    l=Q(0)
    pts={v}
    for d,k in strips(n):
        u=o.scaled(k)
        y=u+(1-u/n)*l
        pts.update((u,y,d))
        bands.append((l,d,u,y))
        l=d
    o.build(pts)
    cap=Q(12776,10000)
    p=r=t=o.a[1]/n
    nodes={Q(1):(p,r,t)}
    names={Q(1):'0'}
    rows={}
    total=0
    s=['import WhitneyLean','import WhitneyWork.IntervalQBand']
    for typ in 'PR':
        for x in sorted(o.tabs[typ]):
            s.append(f'import WhitneyWork.IntervalPoint{typ}{n}_{int(x*36)}')
    s += [f'namespace Whitney.Maximum.Flow.Order{n}','open Q','set_option maxHeartbeats 0','set_option maxRecDepth 30000',
          f'private theorem hn : 9 ≤ {n} := by decide',
          f'private theorem first : RSite {n} {real(Q(1))} {real(r)} ∧ Site {n} {real(Q(1))} {real(p)} ∧ tailAt {n} {real(Q(1))} {real(t)} := Q.init hn (by decide +kernel)']
    for typ,prop,q,part in [('R','RSite',r,'1'),('P','Site',p,'2.1'),('T','tailAt',t,'2.2')]:
        s.append(f'private theorem {typ}0 : {prop} {n} {real(Q(1))} {real(q)} := first.{part}')
    def given(typ,x):
        return f'by have he := Node.point{typ}{n}_{int(x*36)}; norm_num at he ⊢; exact he'
    for i,(a,b,loss,_,_,_) in enumerate(reversed(o.pieces),1):
        (l,d,u,y),= (row for row in bands if row[0]<=a and b<=row[1])
        j=i-1
        e=[loss[0]]
        for k in range(1,n):e.append((n*loss[k]-k*e[-1])/(n-k))
        check(e[-1]==0)
        e=[z*comb(n-1,k) for k,z in enumerate(e)]
        val=max(x+z for x,z in zip(o.shift(a,b,u),loss))+p+1
        if val>cap: print('left fail',n,a,b,float(val),flush=True)
        check(val<=cap)
        total=max(total,val)
        s.append(f'private def e{i} (i : ℕ) : ℚ := ([{",".join(frac(z) for z in e)}] : List ℚ).getD i 0')
        s.append(f'private theorem loss{i} : Loss {n} {real(a)} {real(b)} (fun i => (e{i} i:ℝ)) := Q.make_loss (by decide +kernel)')
        s.append(f'private theorem side{i} : leftCost {n} {real(a)} {real(b)} {real(u)} := Q.left_ok hn (by decide +kernel) (by decide +kernel) loss{i} P{j}')
        rows[l]=[f'side{i}']+rows.get(l,[])
        if a==0:break
        names[a]=str(i)
        t=max(t,ceil(r+e[0]))
        r=min(ceil(r+e[0]),o.tabs['R'].get(a,2))
        p=min(ceil(p+e[0]),r,o.tabs['P'].get(a,2))
        nodes[a]=p,r,t
        R=given('R',a) if r==o.tabs['R'].get(a) else f'Q.nodeR hn loss{i} R{j} (by decide +kernel)'
        P=given('P',a) if p==o.tabs['P'].get(a) else (f'Q.toSite hn (by decide +kernel) R{i}' if p==r else f'Q.nodeP hn loss{i} P{j} (by decide +kernel)')
        s.append(f'private theorem R{i} : RSite {n} {real(a)} {real(r)} := {R}')
        s.append(f'private theorem P{i} : Site {n} {real(a)} {real(p)} := {P}')
        s.append(f'private theorem T{i} : tailAt {n} {real(a)} {real(t)} := Q.nodeT hn loss{i} R{j} T{j} (by decide +kernel)')
    def join(op,L):
        v=L[-1]
        for x in L[:-1][::-1]:v=f'({op} {x} {v})'
        return v
    bnames=[]
    parts=[]
    for i,(l,d,u,y) in enumerate(bands):
        left=join('near_join',rows[l])
        for k in range(12):
            val=o.variation(u,l,d,k+1)+nodes[u][2]+nodes[y][2]
            if val<=cap:break
        check(val<=cap)
        total=max(total,val)
        parts.append(k+1)
        s.append(f'private theorem row{i} : Rows {n} {real(v)} {real(l)} {real(d)} := Q.band hn {k} {left} T{names[u]} T{names[y]} (by decide +kernel) (by decide +kernel)')
        bnames.append('row'+str(i))
    val=2*o.phi(v)+2*nodes[v][2]
    check(val<=cap)
    total=max(total,val)
    s += [f'theorem cell : FirstCell {n} := Q.finish hn T{names[v]} {join("rows_join",bnames)} (by decide +kernel)',f'end Whitney.Maximum.Flow.Order{n}']
    (out/f'IntervalOrder{n}.lean').write_text('\n'.join(s)+'\n')
    print(n,len(o.pieces),parts,float(total),flush=True)
if __name__=='__main__':
    for n in range(9,17):build(n)
