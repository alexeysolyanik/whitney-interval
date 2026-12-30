import WhitneyLean
import WhitneyWork.IntervalShort94
import WhitneyWork.IntervalOrder95
import WhitneyWork.IntervalOrder96
import WhitneyWork.IntervalOrder97
import WhitneyWork.IntervalOrder98
import WhitneyWork.IntervalOrder99

/-! The interval bound directly from integrated differences and a short
partition of the first unit interval. The fixed two-grid data are not
used for the additional orders. -/
namespace Whitney.Maximum.Flow.Short
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem cells99 (hl : 95 ≤ n) (hu : n ≤ 99) : FirstCell n := by
  interval_cases n
  · exact Order95.cell
  · exact Order96.cell
  · exact Order97.cell
  · exact Order98.cell
  · exact Order99.cell

theorem bound99 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 99 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 94 ∨ 104 ≤ n
  · exact bound94 hn hne h
  · exact upper_of_firstCell (by omega) (cells99 (by omega) (by omega))

theorem comparison99 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 99 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(bound99 hn hne hr).trans (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

theorem withChecks99
    (hi : ∀ k : ℕ, 100 ≤ k → k ≤ 103 → Fixed.integrals k)
    (ht : ∀ k : ℕ, 100 ≤ k → k ≤ 103 → Fixed.arithmetic k = true)
    (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) := by
  by_cases h : n ≤ 99 ∨ 104 ≤ n
  · exact comparison99 hn hne h
  · have hl : 100 ≤ n := by omega
    have hu : n ≤ 103 := by omega
    exact ⟨(Fixed.one_order (by omega) (hi n hl hu) (ht n hl hu)).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

end Whitney.Maximum.Flow.Short
