import WhitneyLean
import WhitneyWork.IntervalShort99
import WhitneyWork.IntervalOrder100
import WhitneyWork.IntervalOrder101
import WhitneyWork.IntervalOrder102
import WhitneyWork.IntervalOrder103

/-! The interval bound directly from integrated differences and a short
partition of the first unit interval. The fixed two-grid data are not
used for the additional orders. -/
namespace Whitney.Maximum.Flow.Short
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem cells103 (hl : 100 ≤ n) (hu : n ≤ 103) : FirstCell n := by
  interval_cases n
  · exact Order100.cell
  · exact Order101.cell
  · exact Order102.cell
  · exact Order103.cell

theorem bound103 (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 99 ∨ 104 ≤ n
  · exact bound99 hn hne h
  · exact upper_of_firstCell (by omega) (cells103 (by omega) (by omega))

theorem comparison103 (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(bound103 hn hne).trans (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

end Whitney.Maximum.Flow.Short

