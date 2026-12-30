import WhitneyLean
import WhitneyWork.IntervalShort58
import WhitneyWork.IntervalOrder59
import WhitneyWork.IntervalOrder60
import WhitneyWork.IntervalOrder61

/-! The interval bound directly from integrated differences and a short
partition of the first unit interval. The fixed two-grid data are not
used for the additional orders. -/
namespace Whitney.Maximum.Flow.Short
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem cells61 (hl : 59 ≤ n) (hu : n ≤ 61) : FirstCell n := by
  interval_cases n
  · exact Order59.cell
  · exact Order60.cell
  · exact Order61.cell

theorem bound61 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 61 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 58 ∨ 104 ≤ n
  · exact bound58 hn hne h
  · exact upper_of_firstCell (by omega) (cells61 (by omega) (by omega))

theorem comparison61 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 61 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(bound61 hn hne hr).trans (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

theorem withChecks61
    (hi : ∀ k : ℕ, 62 ≤ k → k ≤ 103 → Fixed.integrals k)
    (ht : ∀ k : ℕ, 62 ≤ k → k ≤ 103 → Fixed.arithmetic k = true)
    (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) := by
  by_cases h : n ≤ 61 ∨ 104 ≤ n
  · exact comparison61 hn hne h
  · have hl : 62 ≤ n := by omega
    have hu : n ≤ 103 := by omega
    exact ⟨(Fixed.one_order (by omega) (hi n hl hu) (ht n hl hu)).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

end Whitney.Maximum.Flow.Short
