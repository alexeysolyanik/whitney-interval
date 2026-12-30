"""Split the interval tests at the knots for separate kernel decisions."""
from pathlib import Path
out=Path('WhitneyWork')
head='namespace Whitney.Maximum.Flow.Fixed\nset_option maxHeartbeats 0\nset_option maxRecDepth 30000'
end='end Whitney.Maximum.Flow.Fixed'
def one(n,K):
    s=f'sheet{n}'
    p='arith'+str(n)+'_'
    names=[]
    def knot(i):return f"({s}.knots[{i}]'(by decide))" if i>=0 else f'⟨1,{s}.start,{s}.start,{s}.start⟩'
    def band(i):return f"({s}.strips[{i}]'(by decide))"
    def declare(i,lines):
        m=f'IntervalNumerals{n}_{i}'
        names.append(m)
        (out/(m+'.lean')).write_text('\n'.join(['import WhitneyLean','import WhitneyWork.IntervalTestSplit',head,*lines,end])+'\n')
    def cons(fun,L,base):
        for h in L[::-1]:base=f'({fun} {h} {base})'
        return base
    for part in range(3):
        v=[]
        for i in range(part,K,3):
            a,b=knot(i),knot(i-1)
            if i==K-1: expr=f'walk {n} {s}.inputs {s}.u {b} [{a}]'
            else:expr=f'(leftCheck {n} {s}.u {a} {b} && stepCheck {n} {s}.inputs {a} {b})'
            v.append(f'theorem {p}step{i} : {expr} = true := by decide +kernel')
        declare(part,v)
    v=[f'theorem {p}other : other {n} {s} = true := by decide +kernel']
    for i in range(13):
        a,b=band(i),band(i-1)+'.d' if i else '0'
        expr=f'stripCheck {n} {s} {b} {a}' if i!=12 else f'cover {n} {s} {b} [{a}]'
        v.append(f'theorem {p}strip{i} : {expr} = true := by decide +kernel')
    declare(3,v)
    W=cons('walk_cons',[p+f'step{i}' for i in range(K-1)],p+f'step{K-1}')
    H=cons('cover_cons',[p+f'strip{i}' for i in range(12)],p+'strip12')
    v=['import WhitneyLean']+['import WhitneyWork.'+m for m in names]+[head]
    v.append(f'theorem arithmetic{n} : arithmetic {n} = true :=\n  test_split {p}other\n    {W}\n    {H}')
    v.append(f'theorem order{n} (h : integrals {n}) : W {n} ≤ ENNReal.ofReal (642124/1000000) :=\n  one_order (by decide) h arithmetic{n}')
    (out/f'IntervalNumeric{n}.lean').write_text('\n'.join(v+[end])+'\n')
    print(n,'numerical files',len(names)+1)
if __name__=='__main__':
    for i,k in [(17,31),(18,31),(19,31),(20,29)]:one(i,k)
