import WhitneyLean
import WhitneyWork.IntervalOrders
import WhitneyWork.IntervalAcross
import WhitneyWork.IntervalFixedData

/-! The remaining hypotheses no longer quantify over continuous functions.
Both use the same fixed list of rational numbers for each order. -/
namespace Whitney.Maximum.Flow.Fixed

def integrals (n : ℕ) := Enclosures n (data n).inputs
def arithmetic (n : ℕ) := test n (data n)

theorem one_order {n : ℕ} (hn : 17 ≤ n) (he : integrals n) (ht : arithmetic n = true) :
    W n ≤ ENNReal.ofReal (642124 / 1000000) :=
  upper_of_firstCell (by omega) (verified (s:=data n) (by omega) he ht)

theorem chain_of_comparisons
    (he : ∀ k : ℕ, 17 ≤ k → k ≤ 103 → integrals k)
    (ht : ∀ k : ℕ, 17 ≤ k → k ≤ 103 → arithmetic k = true)
    {n : ℕ} (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357 / 100000) :=
  chain_of_remaining (fun k h lo => verified (s:=data k) (by omega) (he k h lo) (ht k h lo)) hn hne

end Whitney.Maximum.Flow.Fixed
