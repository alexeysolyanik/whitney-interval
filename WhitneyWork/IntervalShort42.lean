import WhitneyLean
import WhitneyWork.IntervalShort34
import WhitneyWork.IntervalOrder35
import WhitneyWork.IntervalOrder36
import WhitneyWork.IntervalOrder37
import WhitneyWork.IntervalOrder38
import WhitneyWork.IntervalOrder39
import WhitneyWork.IntervalOrder40
import WhitneyWork.IntervalOrder41
import WhitneyWork.IntervalOrder42

/-! The interval bound directly from integrated differences and a short
partition of the first unit interval. The fixed two-grid data are not
used for the additional orders. -/
namespace Whitney.Maximum.Flow.Short
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem cells42 (hl : 35 ≤ n) (hu : n ≤ 42) : FirstCell n := by
  interval_cases n
  · exact Order35.cell
  · exact Order36.cell
  · exact Order37.cell
  · exact Order38.cell
  · exact Order39.cell
  · exact Order40.cell
  · exact Order41.cell
  · exact Order42.cell

theorem bound42 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 42 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 34 ∨ 104 ≤ n
  · exact bound34 hn hne h
  · exact upper_of_firstCell (by omega) (cells42 (by omega) (by omega))

theorem comparison42 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 42 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(bound42 hn hne hr).trans (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

theorem withChecks42
    (hi : ∀ k : ℕ, 43 ≤ k → k ≤ 103 → Fixed.integrals k)
    (ht : ∀ k : ℕ, 43 ≤ k → k ≤ 103 → Fixed.arithmetic k = true)
    (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) := by
  by_cases h : n ≤ 42 ∨ 104 ≤ n
  · exact comparison42 hn hne h
  · have hl : 43 ≤ n := by omega
    have hu : n ≤ 103 := by omega
    exact ⟨(Fixed.one_order (by omega) (hi n hl hu) (ht n hl hu)).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

end Whitney.Maximum.Flow.Short
