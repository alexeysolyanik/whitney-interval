from pathlib import Path
import re
def union(names):
    if len(names)==1:return names[0]
    m=len(names)//2
    return '(Lower.Data.Span.join '+union(names[:m])+' '+union(names[m:])+')'
intro='namespace Whitney.Successive.Sums.Rounded\nopen Whitney.Maximum\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\n'
def create(folder):
    source={}
    for mask in ['IntervalPlain[0-9]*','IntervalReward[0-9]*','IntervalOuter[0-9]*']:
        for path in sorted(folder.glob(mask+'.lean')):
            for s in re.findall(r'theorem block(\d+) : ',path.read_text()):
                i=int(s)
                assert i not in source
                source[i]=path.stem
    assert sorted(source)==list(range(34,6454))
    groups=[]
    for a in range(34,6454,160):
        b=min(6454,a+160)
        required=sorted({source[j] for j in range(a,b)})
        db='import WhitneyLean\nimport WhitneyWork.IntervalClosed\n'+''.join('import WhitneyWork.'+mod+'\n' for mod in required if 'Outer' not in mod)+intro
        for j in range(a,b):
            expr=f'finish (i := {j}) (test := block{j}) (by decide +kernel)'
            if 'Outer' in source[j]:
                expr=f'outer (seal_box (i := {j}) (test := Whitney.Successive.Sums.block{j}) (by decide +kernel))'
            db+=f'theorem seal{j} : Range {j} {j+1} := Lower.Data.Span.one ({expr})\n'
        db+=f'theorem proof{a} : Range {a} {b} :=\n  '+union([f'seal{j}' for j in range(a,b)])+'\nend Whitney.Successive.Sums.Rounded\n'
        title=f'IntervalCheck{len(groups):02d}'
        (folder/(title+'.lean')).write_text(db)
        groups.append((a,title))
    p='import WhitneyLean\nimport WhitneyWork.IntervalComparisons\n'+''.join('import WhitneyWork.'+mod+'\n' for a,mod in groups)+intro
    p+='theorem all_boxes : Range 34 6454 :=\n  '+union(['proof'+str(a) for a,mod in groups])+'\n'
    p+="""
theorem verified_inner : Inner := inner all_boxes

theorem third_interval : ENNReal.ofReal (6425601/10000000) ≤ W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357 / 100000) := third all_boxes

theorem third_rounded : ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357 / 100000) :=
  ⟨Lower.lower_bound,third_interval.2⟩

theorem outside {n : ℕ} (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 8 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357 / 100000) :=
  ⟨(separated_rounded hn hr hne).1,third_rounded⟩

theorem chain_of_first_cells
    (cells : ∀ k : ℕ, 9 ≤ k → k ≤ 103 → FirstCell k)
    {n : ℕ} (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357 / 100000) :=
  rounded_chain_of_local_bounds cells verified_inner hn hne

theorem chain_of_bands
    (bands : ∀ k : ℕ, 9 ≤ k → k ≤ 103 → Flow.Tests k)
    {n : ℕ} (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357 / 100000) :=
  Flow.chain_of_tests bands verified_inner hn hne

theorem chain_of_tables
    (tables : ∀ k : ℕ, 9 ≤ k → k ≤ 103 → Flow.Tables k)
    {n : ℕ} (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357 / 100000) :=
  chain_of_first_cells (fun k h lo => Flow.first_of_tables h (tables k h lo)) hn hne

end Whitney.Successive.Sums.Rounded
"""
    (folder/'IntervalRounded.lean').write_text(p)
    print(len(source),'rectangles',len(groups),'groups')
if __name__=='__main__':create(Path('WhitneyWork'))

