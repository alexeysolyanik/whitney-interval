import WhitneyLean
import WhitneyWork.IntervalOrdinates

/-! No optimization over the roots of a kernel is required.
The value variationSum is obtained by a finite sequence of operations. -/
open Set Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

open Shift
variable {n : ℕ} {a b C L u x y l d : ℝ}

def costParts (n : ℕ) (C L : ℝ) (left : Bool) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => if a < b then riseCost n a b C L left else 0
  | k+1, a, b =>
      let t := a+(b-a)/((k:ℝ)+2)
      (if a < t then riseCost n a t C L left else 0)+costParts n C L left k t b

theorem cost_bound (n : ℕ) (C L : ℝ) (left : Bool) (k : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    Controls (if left then UL n C L else U n C) a b (costParts n C L left k a b) := by
  have one {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) :
      Controls (if left then UL n C L else U n C) s t
        (if s < t then riseCost n s t C L left else 0) := by
    rcases ht.eq_or_lt with rfl|h
    · rw [ite_eq_right (lt_irrefl _)]
      exact Controls.point le_rfl
    · rw [ite_eq_left h]
      exact one_piece hs h n C L left
  induction k generalizing a with
  | zero => exact one ha hab
  | succ k ih =>
    let t := a+(b-a)/((k:ℝ)+2)
    have h₀ : a ≤ t := le_add_of_nonneg_right
      (div_nonneg (sub_nonneg.mpr hab) (by positivity))
    have h₁ : t ≤ b := by
      unfold t
      linarith only [div_le_self (sub_nonneg.mpr hab) (by linarith [Nat.cast_nonneg (α := ℝ) k] :
        1 ≤ (k:ℝ)+2)]
    exact Controls.join h₀ h₁ (one ha h₀) (ih (ha.trans_le h₀) h₁) le_rfl

def variationSum (n k : ℕ) (u L C : ℝ) :=
  2*(costParts n C L true k u (max u (1/L))+costParts n C L false k (max u (1/L)) 1)

theorem variationSum_bound (hu : 0 < u) (hv : u ≤ 1) (hl : 1 ≤ L) (n k : ℕ) (C : ℝ) :
    cutVariation n u L C ≤ variationSum n k u L C := by
  have he := le_max_left u (1/L)
  exact cut_control hu hv hl
    (cost_bound n C L true k hu he)
    (cost_bound n C L false k (hu.trans_le he)
      (max_le hv ((div_le_one (by linarith : 0 < L)).mpr hl)))

theorem right_finite (hn : 9 ≤ n) (hu : 0 < u) (hv : u ≤ 1) (hd : 0 ≤ d)
    (ha : tailAt n u a) (hb : tailAt n (u+h n u*l) b) (k : ℕ)
    (cost : variationSum n k u (1+d/u-d/n) (u*(phi n u-phi n (u+h n u*l))) + a + b ≤ cap) :
    rightCost n l d u := by
  have hl : 1 ≤ 1+d/u-d/n := by
    have hu' := hv.trans (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
    linarith only [div_le_div_of_nonneg_left hd hu hu']
  exact ⟨a,b,ha,hb,(add_le_add_left (add_le_add_left
    (variationSum_bound hu hv hl n k _) _) _).trans cost⟩

end Whitney.Maximum.Flow
