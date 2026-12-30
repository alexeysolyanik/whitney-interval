import WhitneyLean
import WhitneyWork.IntervalLower
import WhitneyWork.MaximumInterval

/-! The two constants separating the third order from the other orders. -/
open scoped ENNReal
noncomputable section
namespace Whitney.Maximum

variable {n : ℕ}

/-- The lower estimate is strict at the rounded decimal. -/
theorem separated_rounded (hn : 0 < n) (hr : n ≤ 8 ∨ 104 ≤ n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 :=
  ⟨(separated_outside hn hr hne).trans (ENNReal.ofReal_le_ofReal (by norm_num)),
    Lower.lower_bound⟩

theorem third_unconditional :
    ENNReal.ofReal (64256/100000) < W 3 ∧ W 3 ≤ ENNReal.ofReal (239/360) :=
  ⟨Lower.lower_bound, Chord.W_three_le⟩

/-- This implication records separately the remaining two hypotheses. -/
theorem rounded_chain_of_cells_and_rows
    (cells : ∀ k : ℕ, 9 ≤ k → k ≤ 103 → FirstCell k)
    (rows : Successive.Cover threshold 5) (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧
    ENNReal.ofReal (64256/100000) < W 3 ∧ W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(separated_of_cells cells hn hne).trans (ENNReal.ofReal_le_ofReal (by norm_num)),
    Lower.lower_bound, (third_at_threshold rows).trans
      (ENNReal.ofReal_le_ofReal (by norm_num [threshold]))⟩

end Whitney.Maximum

