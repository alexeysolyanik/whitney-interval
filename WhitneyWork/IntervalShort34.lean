import WhitneyLean
import WhitneyWork.IntervalShort28
import WhitneyWork.IntervalOrder29
import WhitneyWork.IntervalOrder30
import WhitneyWork.IntervalOrder31
import WhitneyWork.IntervalOrder32
import WhitneyWork.IntervalOrder33
import WhitneyWork.IntervalOrder34

/-! The interval bound directly from integrated differences and a short
partition of the first unit interval. The fixed two-grid data are not
used for the additional orders. -/
namespace Whitney.Maximum.Flow.Short
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem cells34 (hl : 29 ≤ n) (hu : n ≤ 34) : FirstCell n := by
  interval_cases n
  · exact Order29.cell
  · exact Order30.cell
  · exact Order31.cell
  · exact Order32.cell
  · exact Order33.cell
  · exact Order34.cell

theorem bound34 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 34 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 28 ∨ 104 ≤ n
  · exact bound28 hn hne h
  · exact upper_of_firstCell (by omega) (cells34 (by omega) (by omega))

theorem comparison34 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 34 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(bound34 hn hne hr).trans (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

theorem withChecks34
    (hi : ∀ k : ℕ, 35 ≤ k → k ≤ 103 → Fixed.integrals k)
    (ht : ∀ k : ℕ, 35 ≤ k → k ≤ 103 → Fixed.arithmetic k = true)
    (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) := by
  by_cases h : n ≤ 34 ∨ 104 ≤ n
  · exact comparison34 hn hne h
  · have hl : 35 ≤ n := by omega
    have hu : n ≤ 103 := by omega
    exact ⟨(Fixed.one_order (by omega) (hi n hl hu) (ht n hl hu)).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

end Whitney.Maximum.Flow.Short
