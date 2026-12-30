import WhitneyLean
import WhitneyWork.IntervalShort61
import WhitneyWork.IntervalOrder62
import WhitneyWork.IntervalOrder63
import WhitneyWork.IntervalOrder64
import WhitneyWork.IntervalOrder65
import WhitneyWork.IntervalOrder66
import WhitneyWork.IntervalOrder67

/-! The interval bound directly from integrated differences and a short
partition of the first unit interval. The fixed two-grid data are not
used for the additional orders. -/
namespace Whitney.Maximum.Flow.Short
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem cells67 (hl : 62 ≤ n) (hu : n ≤ 67) : FirstCell n := by
  interval_cases n
  · exact Order62.cell
  · exact Order63.cell
  · exact Order64.cell
  · exact Order65.cell
  · exact Order66.cell
  · exact Order67.cell

theorem bound67 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 67 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 61 ∨ 104 ≤ n
  · exact bound61 hn hne h
  · exact upper_of_firstCell (by omega) (cells67 (by omega) (by omega))

theorem comparison67 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 67 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(bound67 hn hne hr).trans (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

theorem withChecks67
    (hi : ∀ k : ℕ, 68 ≤ k → k ≤ 103 → Fixed.integrals k)
    (ht : ∀ k : ℕ, 68 ≤ k → k ≤ 103 → Fixed.arithmetic k = true)
    (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) := by
  by_cases h : n ≤ 67 ∨ 104 ≤ n
  · exact comparison67 hn hne h
  · have hl : 68 ≤ n := by omega
    have hu : n ≤ 103 := by omega
    exact ⟨(Fixed.one_order (by omega) (hi n hl hu) (ht n hl hu)).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

end Whitney.Maximum.Flow.Short
