import WhitneyLean
import WhitneyWork.IntervalComparisons
import WhitneyWork.IntervalCheck00
import WhitneyWork.IntervalCheck01
import WhitneyWork.IntervalCheck02
import WhitneyWork.IntervalCheck03
import WhitneyWork.IntervalCheck04
import WhitneyWork.IntervalCheck05
import WhitneyWork.IntervalCheck06
import WhitneyWork.IntervalCheck07
import WhitneyWork.IntervalCheck08
import WhitneyWork.IntervalCheck09
import WhitneyWork.IntervalCheck10
import WhitneyWork.IntervalCheck11
import WhitneyWork.IntervalCheck12
import WhitneyWork.IntervalCheck13
import WhitneyWork.IntervalCheck14
import WhitneyWork.IntervalCheck15
import WhitneyWork.IntervalCheck16
import WhitneyWork.IntervalCheck17
import WhitneyWork.IntervalCheck18
import WhitneyWork.IntervalCheck19
import WhitneyWork.IntervalCheck20
import WhitneyWork.IntervalCheck21
import WhitneyWork.IntervalCheck22
import WhitneyWork.IntervalCheck23
import WhitneyWork.IntervalCheck24
import WhitneyWork.IntervalCheck25
import WhitneyWork.IntervalCheck26
import WhitneyWork.IntervalCheck27
import WhitneyWork.IntervalCheck28
import WhitneyWork.IntervalCheck29
import WhitneyWork.IntervalCheck30
import WhitneyWork.IntervalCheck31
import WhitneyWork.IntervalCheck32
import WhitneyWork.IntervalCheck33
import WhitneyWork.IntervalCheck34
import WhitneyWork.IntervalCheck35
import WhitneyWork.IntervalCheck36
import WhitneyWork.IntervalCheck37
import WhitneyWork.IntervalCheck38
import WhitneyWork.IntervalCheck39
import WhitneyWork.IntervalCheck40
namespace Whitney.Successive.Sums.Rounded
open Whitney.Maximum
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem all_boxes : Range 34 6454 :=
  (Lower.Data.Span.join (Lower.Data.Span.join (Lower.Data.Span.join (Lower.Data.Span.join (Lower.Data.Span.join proof34 proof194) (Lower.Data.Span.join proof354 (Lower.Data.Span.join proof514 proof674))) (Lower.Data.Span.join (Lower.Data.Span.join proof834 proof994) (Lower.Data.Span.join proof1154 (Lower.Data.Span.join proof1314 proof1474)))) (Lower.Data.Span.join (Lower.Data.Span.join (Lower.Data.Span.join proof1634 proof1794) (Lower.Data.Span.join proof1954 (Lower.Data.Span.join proof2114 proof2274))) (Lower.Data.Span.join (Lower.Data.Span.join proof2434 proof2594) (Lower.Data.Span.join proof2754 (Lower.Data.Span.join proof2914 proof3074))))) (Lower.Data.Span.join (Lower.Data.Span.join (Lower.Data.Span.join (Lower.Data.Span.join proof3234 proof3394) (Lower.Data.Span.join proof3554 (Lower.Data.Span.join proof3714 proof3874))) (Lower.Data.Span.join (Lower.Data.Span.join proof4034 proof4194) (Lower.Data.Span.join proof4354 (Lower.Data.Span.join proof4514 proof4674)))) (Lower.Data.Span.join (Lower.Data.Span.join (Lower.Data.Span.join proof4834 proof4994) (Lower.Data.Span.join proof5154 (Lower.Data.Span.join proof5314 proof5474))) (Lower.Data.Span.join (Lower.Data.Span.join proof5634 (Lower.Data.Span.join proof5794 proof5954)) (Lower.Data.Span.join proof6114 (Lower.Data.Span.join proof6274 proof6434))))))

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
