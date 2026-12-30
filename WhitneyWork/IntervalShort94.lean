import WhitneyLean
import WhitneyWork.IntervalShort89
import WhitneyWork.IntervalOrder90
import WhitneyWork.IntervalOrder91
import WhitneyWork.IntervalOrder92
import WhitneyWork.IntervalOrder93
import WhitneyWork.IntervalOrder94

/-! The interval bound directly from integrated differences and a short
partition of the first unit interval. The fixed two-grid data are not
used for the additional orders. -/
namespace Whitney.Maximum.Flow.Short
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem cells94 (hl : 90 ≤ n) (hu : n ≤ 94) : FirstCell n := by
  interval_cases n
  · exact Order90.cell
  · exact Order91.cell
  · exact Order92.cell
  · exact Order93.cell
  · exact Order94.cell

theorem bound94 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 94 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 89 ∨ 104 ≤ n
  · exact bound89 hn hne h
  · exact upper_of_firstCell (by omega) (cells94 (by omega) (by omega))

theorem comparison94 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 94 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(bound94 hn hne hr).trans (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

theorem withChecks94
    (hi : ∀ k : ℕ, 95 ≤ k → k ≤ 103 → Fixed.integrals k)
    (ht : ∀ k : ℕ, 95 ≤ k → k ≤ 103 → Fixed.arithmetic k = true)
    (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) := by
  by_cases h : n ≤ 94 ∨ 104 ≤ n
  · exact comparison94 hn hne h
  · have hl : 95 ≤ n := by omega
    have hu : n ≤ 103 := by omega
    exact ⟨(Fixed.one_order (by omega) (hi n hl hu) (ht n hl hu)).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

end Whitney.Maximum.Flow.Short
