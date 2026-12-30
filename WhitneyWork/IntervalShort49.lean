import WhitneyLean
import WhitneyWork.IntervalShort42
import WhitneyWork.IntervalOrder43
import WhitneyWork.IntervalOrder44
import WhitneyWork.IntervalOrder45
import WhitneyWork.IntervalOrder46
import WhitneyWork.IntervalOrder47
import WhitneyWork.IntervalOrder48
import WhitneyWork.IntervalOrder49

/-! The interval bound directly from integrated differences and a short
partition of the first unit interval. The fixed two-grid data are not
used for the additional orders. -/
namespace Whitney.Maximum.Flow.Short
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem cells49 (hl : 43 ≤ n) (hu : n ≤ 49) : FirstCell n := by
  interval_cases n
  · exact Order43.cell
  · exact Order44.cell
  · exact Order45.cell
  · exact Order46.cell
  · exact Order47.cell
  · exact Order48.cell
  · exact Order49.cell

theorem bound49 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 49 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 42 ∨ 104 ≤ n
  · exact bound42 hn hne h
  · exact upper_of_firstCell (by omega) (cells49 (by omega) (by omega))

theorem comparison49 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 49 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(bound49 hn hne hr).trans (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

theorem withChecks49
    (hi : ∀ k : ℕ, 50 ≤ k → k ≤ 103 → Fixed.integrals k)
    (ht : ∀ k : ℕ, 50 ≤ k → k ≤ 103 → Fixed.arithmetic k = true)
    (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) := by
  by_cases h : n ≤ 49 ∨ 104 ≤ n
  · exact comparison49 hn hne h
  · have hl : 50 ≤ n := by omega
    have hu : n ≤ 103 := by omega
    exact ⟨(Fixed.one_order (by omega) (hi n hl hu) (ht n hl hu)).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

end Whitney.Maximum.Flow.Short
