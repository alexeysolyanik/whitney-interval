import WhitneyLean
import WhitneyWork.IntervalRounded
import WhitneyWork.IntervalOrder9
import WhitneyWork.IntervalOrder10
import WhitneyWork.IntervalOrder11
import WhitneyWork.IntervalOrder12
import WhitneyWork.IntervalOrder13
import WhitneyWork.IntervalOrder14
import WhitneyWork.IntervalOrder15
import WhitneyWork.IntervalOrder16

namespace Whitney.Maximum.Flow
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem first_9_16 (hl : 9 ≤ n) (hu : n ≤ 16) : FirstCell n := by
  interval_cases n
  · exact Order9.cell
  · exact Order10.cell
  · exact Order11.cell
  · exact Order12.cell
  · exact Order13.cell
  · exact Order14.cell
  · exact Order15.cell
  · exact Order16.cell

theorem bound_9_16 (hl : 9 ≤ n) (hu : n ≤ 16) :
    W n ≤ ENNReal.ofReal (642124/1000000) :=
  upper_of_firstCell hl (first_9_16 hl hu)

theorem bound (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 16 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 8 ∨ 104 ≤ n
  · exact separated_outside hn h hne
  · exact bound_9_16 (by omega) (by omega)

theorem chain (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 16 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357 / 100000) :=
  ⟨(bound hn hne hr).trans (ENNReal.ofReal_le_ofReal (by norm_num)),third_rounded⟩

theorem chain_of_remaining
    (cells : ∀ k : ℕ, 17 ≤ k → k ≤ 103 → FirstCell k)
    (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357 / 100000) := by
  apply chain_of_first_cells _ hn hne
  intro k hk hk'
  rcases le_or_gt k 16 with h|h
  · exact first_9_16 hk h
  · exact cells k h hk'

end Whitney.Maximum.Flow
