import WhitneyLean
import WhitneyWork.IntervalShort49
import WhitneyWork.IntervalOrder50
import WhitneyWork.IntervalOrder51
import WhitneyWork.IntervalOrder52
import WhitneyWork.IntervalOrder53
import WhitneyWork.IntervalOrder54
import WhitneyWork.IntervalOrder55
import WhitneyWork.IntervalOrder56
import WhitneyWork.IntervalOrder57
import WhitneyWork.IntervalOrder58

/-! The interval bound directly from integrated differences and a short
partition of the first unit interval. The fixed two-grid data are not
used for the additional orders. -/
namespace Whitney.Maximum.Flow.Short
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem cells58 (hl : 50 ≤ n) (hu : n ≤ 58) : FirstCell n := by
  interval_cases n
  · exact Order50.cell
  · exact Order51.cell
  · exact Order52.cell
  · exact Order53.cell
  · exact Order54.cell
  · exact Order55.cell
  · exact Order56.cell
  · exact Order57.cell
  · exact Order58.cell

theorem bound58 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 58 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 49 ∨ 104 ≤ n
  · exact bound49 hn hne h
  · exact upper_of_firstCell (by omega) (cells58 (by omega) (by omega))

theorem comparison58 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 58 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(bound58 hn hne hr).trans (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

theorem withChecks58
    (hi : ∀ k : ℕ, 59 ≤ k → k ≤ 103 → Fixed.integrals k)
    (ht : ∀ k : ℕ, 59 ≤ k → k ≤ 103 → Fixed.arithmetic k = true)
    (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) := by
  by_cases h : n ≤ 58 ∨ 104 ≤ n
  · exact comparison58 hn hne h
  · have hl : 59 ≤ n := by omega
    have hu : n ≤ 103 := by omega
    exact ⟨(Fixed.one_order (by omega) (hi n hl hu) (ht n hl hu)).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

end Whitney.Maximum.Flow.Short
