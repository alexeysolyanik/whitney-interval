import WhitneyLean
import WhitneyWork.IntervalKernelFormula
import WhitneyWork.IntervalNumeric17

/-! The interval comparison, with the remaining numerical statements
spelled out in the type of the general implication. -/
namespace Whitney.Maximum.Flow.Fixed

open Whitney.Successive.Sums.Rounded

theorem third :
    ENNReal.ofReal (6425601/10000000) ≤ W 3 ∧ W 3 ≤ ENNReal.ofReal (64357/100000) :=
  third_interval

theorem comparison {n : ℕ} (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 16 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  Flow.chain hn hne hr

theorem comparison_of_checks
    (he : ∀ k : ℕ, 17 ≤ k → k ≤ 103 → integrals k)
    (ht : ∀ k : ℕ, 18 ≤ k → k ≤ 103 → arithmetic k = true)
    {n : ℕ} (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) := by
  apply chain_of_comparisons he _ hn hne
  intro k hk hk'
  rcases hk.eq_or_lt with h|h
  · subst k
    exact arithmetic17
  · exact ht k h hk'

end Whitney.Maximum.Flow.Fixed
