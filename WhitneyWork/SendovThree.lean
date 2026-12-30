import WhitneyLean
import WhitneyWork.SendovInterpolation
import WhitneyWork.SendovShort

/-!
Choose x where |f - L₂ f| takes its maximum M. The inequality for the
single interval containing x forces M ≤ K ω₃(f). No bound on best
approximation, nor normalization by a possibly zero modulus, occurs here.
-/

open scoped ENNReal
open Set Polynomial
noncomputable section
namespace Whitney.Sendov

theorem ErrorData.reflect {g : ℝ → ℝ} {w M : ℝ} (H : ErrorData g w M) :
    ErrorData (fun t => g (1-t)) w M := by
  refine ⟨H.nonneg, ?_, by simpa using H.last, ?_, by simpa using H.first, ?_⟩
  · intro t ht
    exact H.size _ ⟨by linarith [ht.2],by linarith [ht.1]⟩
  · rw [show (1:ℝ)-1/2 = 1/2 by norm_num]; exact H.middle
  · intro x h hx
    have e : (fun t => g (1-t)) = (fun t => g (-1*t+1)) := by
      funext t
      rw [show (1:ℝ)-t = -1*t+1 by ring]
    rw [e,diff_comp_affine]
    apply H.diff_le
    intro j hj
    obtain ⟨hl,hr⟩ := hx j hj
    constructor <;> linarith

theorem order_three_of_cover {num den : ℕ} (C : Covered 0 2 num den) :
    IsInterpolationBound 3 (ENNReal.ofReal ((num:ℝ)/den)) := by
  intro f hf
  let u := fun t => f t - (interp 3 f).eval t
  have hu : ContinuousOn u (Icc 0 1) := hf.sub (interp 3 f).continuous.continuousOn
  have hω : modulus 3 f (Icc 0 1) ≠ ∞ := by
    obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf.abs
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (modulus_le_of_abs_le (M := |f a|) (fun _ hx => ha hx))
  let w := (modulus 3 f (Icc 0 1)).toReal
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hu.abs
  have H : ErrorData u w |u x| := by
    refine ⟨ENNReal.toReal_nonneg, fun _ ht => hmax ht, ?_, ?_, ?_, ?_⟩
    · simp [u,interp_three]
    · norm_num [u,interp_three]
    · norm_num [u,interp_three]
    · intro a h ha
      unfold u
      rw [diff_sub_polynomial _ _ _ _ (interp_degree (by decide : 2 ≤ 3) f)]
      have hh := le_modulus (f := f) ha
      rw [Real.eNorm_eq_ofReal_abs] at hh
      exact (ENNReal.ofReal_le_iff_le_toReal hω).mp hh
  have hb : |u x| ≤ num/(den:ℝ)*w := by
    by_cases h : x ≤ 1/2
    · exact C u w _ H x (by norm_num; exact ⟨hx.1,h⟩) rfl
    · exact C _ w _ H.reflect (1-x) (by
        norm_num
        constructor <;> linarith [hx.2])
        (by rw [sub_sub_cancel])
  refine supDist_le_iff.mpr fun t ht => ?_
  rw [Real.eNorm_eq_ofReal_abs]
  have h := ENNReal.ofReal_le_ofReal (le_trans (hmax ht) hb)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hω] at h
  exact h

/-- The short calculation with 80 sums. -/
theorem order_three_short :
    IsInterpolationBound 3 (ENNReal.ofReal (12857/10000)) := by
  simpa only [Nat.cast_ofNat] using order_three_of_cover Short_cover

theorem third_lt_nine_sevenths :
    sInf {K | IsInterpolationBound 3 K} < 9/7 := by
  have h : ENNReal.ofReal (12857/10000) < ENNReal.ofReal (9/7) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 7)] at h
  norm_num at h
  exact lt_of_le_of_lt (sInf_le (show IsInterpolationBound 3 _ from order_three_short)) h

end Whitney.Sendov
