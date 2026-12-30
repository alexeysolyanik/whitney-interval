import WhitneyLean
import WhitneyWork.Chord
import WhitneyWork.MaximumOneOhFour
import WhitneyWork.SuccessiveEstimates

/-!
Two independent questions on the interval. The middle orders enter only
the comparison with order three. The table of third differences enters
only the numerical upper bound at order three.
-/
open scoped ENNReal
noncomputable section
namespace Whitney.Maximum

variable {n : ℕ}

/-- This estimate uses no table from the successive estimates. -/
theorem chord_strict : W 3 < 2/3 := by
  have he : ENNReal.ofReal ((2:ℝ)/3) = 2/3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← he]
  exact Chord.W_three_le.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))

/-- The gap available without making any further assumption on the four contacts. -/
theorem separated_outside (hn : 0 < n) (hr : n ≤ 8 ∨ 104 ≤ n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (642124 / 1000000) := by
  rcases hr with h | h
  · rcases lt_or_ge n 4 with h4 | h4
    · rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
      · rw [W_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_div_of_pos (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · exact W_two_le.trans (ENNReal.ofReal_le_ofReal (by norm_num))
    · exact (small_upper h4 h).trans (ENNReal.ofReal_le_ofReal (by norm_num))
  · exact upper_104 h

theorem strict_outside (hn : 0 < n) (hr : n ≤ 8 ∨ 104 ≤ n) : W n < 2/3 :=
  (outside_9_103 hn hr).1.trans_lt chord_strict

/-- Only the 95 first-cell estimates are needed for the separation. -/
theorem separated_of_cells (cells : ∀ k : ℕ, 9 ≤ k → k ≤ 103 → FirstCell k)
    (hn : 0 < n) (hne : n ≠ 3) : W n ≤ ENNReal.ofReal (642124 / 1000000) := by
  by_cases hr : n ≤ 8 ∨ 104 ≤ n
  · exact separated_outside hn hr hne
  · exact upper_of_firstCell (by omega) (cells n (by omega) (by omega))

theorem third_of_five_rounds (rows : Successive.Cover (64356369/100000000) 5) :
    W 3 ≤ ENNReal.ofReal (64356369/100000000) :=
  Successive.third_of_cover (by norm_num) rows

/-- Full numerical target. Both finite inputs are visible in the statement. -/
theorem interval_of_cells_and_rows
    (cells : ∀ k : ℕ, 9 ≤ k → k ≤ 103 → FirstCell k)
    (rows : Successive.Cover (64356369/100000000) 5) (hn : 0 < n) :
    W n ≤ W 3 ∧ (W n = W 3 ↔ n = 3) ∧ W 3 ≤ ENNReal.ofReal (64356369/100000000) := by
  have h := maximum_of_cell_9_103 cells hn
  refine ⟨h.1, ⟨fun he => ?_, fun he => he ▸ rfl⟩, third_of_five_rounds rows⟩
  by_contra hne
  exact (h.2 hne).ne he

/-- The strict two-thirds estimate needs no refined bounds for order three. -/
theorem strict_of_cells (cells : ∀ k : ℕ, 9 ≤ k → k ≤ 103 → FirstCell k)
    (hn : 0 < n) : W n < 2/3 :=
  (maximum_of_cell_9_103 cells hn).1.trans_lt chord_strict

/-- The threshold used when every round is recomputed at precision 10^(-15). -/
def threshold : ℝ := 643563680620671 / 1000000000000000

theorem third_at_threshold (rows : Successive.Cover threshold 5) :
    W 3 ≤ ENNReal.ofReal threshold :=
  Successive.third_of_cover (by norm_num [threshold]) rows

/-- Conditional statement of the interval bound. The two outstanding
proof obligations are separate from one another. -/
theorem interval_bound
    (cells : ∀ k : ℕ, 9 ≤ k → k ≤ 103 → FirstCell k)
    (rows : Successive.Cover threshold 5) (hn : 0 < n) :
    W n ≤ W 3 ∧ (W n = W 3 ↔ n = 3) ∧ W 3 ≤ ENNReal.ofReal threshold := by
  have h := maximum_of_cell_9_103 cells hn
  refine ⟨h.1, ⟨fun he => ?_, fun he => he ▸ rfl⟩, third_at_threshold rows⟩
  by_contra hne
  exact (h.2 hne).ne he

end Whitney.Maximum
