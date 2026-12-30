import WhitneyLean
import WhitneyWork.IntervalShort67
import WhitneyWork.IntervalOrder68
import WhitneyWork.IntervalOrder69
import WhitneyWork.IntervalOrder70
import WhitneyWork.IntervalOrder71
import WhitneyWork.IntervalOrder72
import WhitneyWork.IntervalOrder73
import WhitneyWork.IntervalOrder74

/-! The interval bound directly from integrated differences and a short
partition of the first unit interval. The fixed two-grid data are not
used for the additional orders. -/
namespace Whitney.Maximum.Flow.Short
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem cells74 (hl : 68 ≤ n) (hu : n ≤ 74) : FirstCell n := by
  interval_cases n
  · exact Order68.cell
  · exact Order69.cell
  · exact Order70.cell
  · exact Order71.cell
  · exact Order72.cell
  · exact Order73.cell
  · exact Order74.cell

theorem bound74 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 74 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 67 ∨ 104 ≤ n
  · exact bound67 hn hne h
  · exact upper_of_firstCell (by omega) (cells74 (by omega) (by omega))

theorem comparison74 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 74 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(bound74 hn hne hr).trans (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

theorem withChecks74
    (hi : ∀ k : ℕ, 75 ≤ k → k ≤ 103 → Fixed.integrals k)
    (ht : ∀ k : ℕ, 75 ≤ k → k ≤ 103 → Fixed.arithmetic k = true)
    (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) := by
  by_cases h : n ≤ 74 ∨ 104 ≤ n
  · exact comparison74 hn hne h
  · have hl : 75 ≤ n := by omega
    have hu : n ≤ 103 := by omega
    exact ⟨(Fixed.one_order (by omega) (hi n hl hu) (ht n hl hu)).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

end Whitney.Maximum.Flow.Short
