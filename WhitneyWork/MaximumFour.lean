import WhitneyLean
import WhitneyWork.MaximumTriangles

/-! Fourth order. Normalize the first two contacts to 0 and 1,
and arrange by reflection that twice the third position fits. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

open Mesh
variable {n s A : ℕ} {f : ℝ → ℝ} {T q : ℝ}

def From (a : ℝ) : Prop :=
  ∀ ⦃f : ℝ → ℝ⦄ ⦃T q : ℝ⦄, Signal 4 f T → f 0 = 1 → f 1 = -1 → f q = 1 →
    2*q ≤ T → a ≤ q → False

theorem fourth_tail (hv : (⟨2,385,0,8,1023,1023⟩ : Mesh).Verified 4) : From 24 := by
  intro f T q H h₀ h₁ _ hq h
  apply impossible hv (by decide) (H.stretch (show (0:ℝ)<4 by norm_num))
    (u := 0) (v := 1) le_rfl zero_le_one le_rfl (by simp) (by simp)
  · norm_num [nodeAt];linarith
  · norm_num [nodeAt,h₀]
  · norm_num [nodeAt,h₁]
  · norm_num
  · norm_num

theorem fourth_step {b : ℝ} (hs : 0 < s) (hsize : 4*A+1 < 1023)
    (hv : (⟨2,4*A+1,0,2*s,2*A+1,1023⟩ : Mesh).Verified 4)
    (hcross : b ≤ ((A:ℝ)+1)/s) (ht : From b) : From (A/(s:ℝ)) := by
  intro f T q H h₀ h₁ h₂ hq h
  have hp : (0:ℝ) < s := by positivity
  by_cases hb : b ≤ q
  · exact ht H h₀ h₁ h₂ hq hb
  have hl := (div_le_iff₀ hp).mp h
  have hu := (lt_div_iff₀ hp).mp ((not_le.mp hb).trans_le hcross)
  let u := s*q-A
  have e : 0 ≤ u := by unfold u;linarith
  have e' : u ≤ 1 := by unfold u;linarith
  apply impossible hv (by decide) (H.stretch hp) e e' le_rfl (by simp) (by simp)
  · change nodeAt 2 u 1 (4*A+1) ≤ _
    rw [show 4*A+1 = 2*(2*A)+1 by ring,node_at (by decide) _ (by decide)]
    norm_num
    unfold u
    linarith [mul_le_mul_of_nonneg_left hq hp.le]
  · simpa [nodeAt] using h₀
  · change f (nodeAt 2 u 1 (2*s)/s) = -1
    rw [nodeAt,Nat.mul_div_cancel_left _ (by decide)]
    simpa [div_self hp.ne'] using h₁
  · intro _
    change f (nodeAt 2 u 1 (2*A+1)/s) = 1
    rw [node_at (by decide) _ (by decide)]
    simp [u,mul_div_cancel_left₀ _ hp.ne',h₂]
  · exact fun h => (Nat.not_le_of_lt hsize h).elim

theorem fourth_all (hv : From 2) (H : Signal 4 f T) (h₀ : f 0 = 1)
    (h₁ : f 1 = -1) (h₂ : f q = 1) (hp : 1 < q) (hq : 2*q ≤ T) : False := by
  rcases le_total 2 q with h|h
  · exact hv H h₀ h₁ h₂ hq h
  have e := H.step (2-q) (q-1) (by
    intro j hj;interval_cases j <;> constructor <;> push_cast <;> linarith)
  norm_num [diff,Finset.sum_range_succ,Nat.choose] at e
  rw [show 2-q+2*(q-1) = q by ring,h₁,h₂] at e
  have hh (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ T) := abs_le.mp (H.size _ ⟨hl,hu⟩)
  linarith [(abs_le.mp e).2,hh (2-q) (by linarith) (by linarith),
    hh (2-q+3*(q-1)) (by linarith) (by linarith),hh (2-q+4*(q-1)) (by linarith) (by linarith)]

end Whitney.Maximum
