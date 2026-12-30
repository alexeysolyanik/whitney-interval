import WhitneyLean
import WhitneyWork.IntervalShort84
import WhitneyWork.IntervalOrder85
import WhitneyWork.IntervalOrder86
import WhitneyWork.IntervalOrder87
import WhitneyWork.IntervalOrder88
import WhitneyWork.IntervalOrder89

/-! The interval bound directly from integrated differences and a short
partition of the first unit interval. The fixed two-grid data are not
used for the additional orders. -/
namespace Whitney.Maximum.Flow.Short
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem cells89 (hl : 85 ≤ n) (hu : n ≤ 89) : FirstCell n := by
  interval_cases n
  · exact Order85.cell
  · exact Order86.cell
  · exact Order87.cell
  · exact Order88.cell
  · exact Order89.cell

theorem bound89 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 89 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 84 ∨ 104 ≤ n
  · exact bound84 hn hne h
  · exact upper_of_firstCell (by omega) (cells89 (by omega) (by omega))

theorem comparison89 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 89 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(bound89 hn hne hr).trans (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

theorem withChecks89
    (hi : ∀ k : ℕ, 90 ≤ k → k ≤ 103 → Fixed.integrals k)
    (ht : ∀ k : ℕ, 90 ≤ k → k ≤ 103 → Fixed.arithmetic k = true)
    (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) := by
  by_cases h : n ≤ 89 ∨ 104 ≤ n
  · exact comparison89 hn hne h
  · have hl : 90 ≤ n := by omega
    have hu : n ≤ 103 := by omega
    exact ⟨(Fixed.one_order (by omega) (hi n hl hu) (ht n hl hu)).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

end Whitney.Maximum.Flow.Short
