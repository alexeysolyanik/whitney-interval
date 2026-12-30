import WhitneyLean
import WhitneyWork.IntervalShort74
import WhitneyWork.IntervalOrder75
import WhitneyWork.IntervalOrder76
import WhitneyWork.IntervalOrder77
import WhitneyWork.IntervalOrder78
import WhitneyWork.IntervalOrder79
import WhitneyWork.IntervalOrder80
import WhitneyWork.IntervalOrder81
import WhitneyWork.IntervalOrder82
import WhitneyWork.IntervalOrder83
import WhitneyWork.IntervalOrder84

/-! The interval bound directly from integrated differences and a short
partition of the first unit interval. The fixed two-grid data are not
used for the additional orders. -/
namespace Whitney.Maximum.Flow.Short
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem cells84 (hl : 75 ≤ n) (hu : n ≤ 84) : FirstCell n := by
  interval_cases n
  · exact Order75.cell
  · exact Order76.cell
  · exact Order77.cell
  · exact Order78.cell
  · exact Order79.cell
  · exact Order80.cell
  · exact Order81.cell
  · exact Order82.cell
  · exact Order83.cell
  · exact Order84.cell

theorem bound84 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 84 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 74 ∨ 104 ≤ n
  · exact bound74 hn hne h
  · exact upper_of_firstCell (by omega) (cells84 (by omega) (by omega))

theorem comparison84 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 84 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(bound84 hn hne hr).trans (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

theorem withChecks84
    (hi : ∀ k : ℕ, 85 ≤ k → k ≤ 103 → Fixed.integrals k)
    (ht : ∀ k : ℕ, 85 ≤ k → k ≤ 103 → Fixed.arithmetic k = true)
    (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) := by
  by_cases h : n ≤ 84 ∨ 104 ≤ n
  · exact comparison84 hn hne h
  · have hl : 85 ≤ n := by omega
    have hu : n ≤ 103 := by omega
    exact ⟨(Fixed.one_order (by omega) (hi n hl hu) (ht n hl hu)).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

end Whitney.Maximum.Flow.Short
