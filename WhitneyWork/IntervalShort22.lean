import WhitneyLean
import WhitneyWork.IntervalReport
import WhitneyWork.IntervalNumeric18
import WhitneyWork.IntervalNumeric19
import WhitneyWork.IntervalNumeric20
import WhitneyWork.IntervalOrder17
import WhitneyWork.IntervalOrder18
import WhitneyWork.IntervalOrder19
import WhitneyWork.IntervalOrder20
import WhitneyWork.IntervalOrder21
import WhitneyWork.IntervalOrder22

/-! The interval bound directly from integrated differences and a short
partition of the first unit interval. The fixed two-grid data are not
used for the additional orders. -/
namespace Whitney.Maximum.Flow.Short
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem cells22 (hl : 17 ≤ n) (hu : n ≤ 22) : FirstCell n := by
  interval_cases n
  · exact Order17.cell
  · exact Order18.cell
  · exact Order19.cell
  · exact Order20.cell
  · exact Order21.cell
  · exact Order22.cell

theorem bound22 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 22 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 16 ∨ 104 ≤ n
  · exact Flow.bound hn hne h
  · exact upper_of_firstCell (by omega) (cells22 (by omega) (by omega))

theorem comparison22 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 22 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(bound22 hn hne hr).trans (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

theorem withChecks22
    (hi : ∀ k : ℕ, 23 ≤ k → k ≤ 103 → Fixed.integrals k)
    (ht : ∀ k : ℕ, 23 ≤ k → k ≤ 103 → Fixed.arithmetic k = true)
    (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) := by
  by_cases h : n ≤ 22 ∨ 104 ≤ n
  · exact comparison22 hn hne h
  · have hl : 23 ≤ n := by omega
    have hu : n ≤ 103 := by omega
    exact ⟨(Fixed.one_order (by omega) (hi n hl hu) (ht n hl hu)).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

end Whitney.Maximum.Flow.Short
