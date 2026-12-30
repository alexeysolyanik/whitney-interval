import WhitneyLean
import WhitneyWork.MaximumOneOhFour

/-! Propagation of single-site estimates from a rational argument to all smaller
arguments. We identify the interpolant at the intermediate scale directly. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Flow
variable {n : ℕ} {f : ℝ → ℝ} {a b s t u v : ℝ}

def resized (n : ℕ) (f : ℝ → ℝ) (s : ℝ) :=
  translated f 0 s (interpolant n (mass n f s))

theorem resized_normal (H : Normalized n f) (hs : 0 < s) (hu : s ≤ 1) :
    Normalized n (resized n f s) := by
  have he : mass n f s = shiftedMass n f 0 s := by
    funext j
    simp [mass,shiftedMass,mul_comm]
  unfold resized
  rw [he]
  refine H.translated_grid hs ?_
  intro x hx
  simpa only [zero_add] using (show s*x ∈ Icc (0:ℝ) n from
    ⟨mul_nonneg hs.le hx.1,(mul_le_of_le_one_left hx.1 hu).trans hx.2⟩)

theorem interpolant_speed (n : ℕ) (p : ℕ → ℝ) (v : ℝ) :
    (derivative (interpolant n p)).eval v =
      pairing n p (dd n (factor n v)) := by
  have hd : HasDerivAt (fun z => ∑ i ∈ Finset.range (n+1), p i * factor n z i)
      (pairing n p (dd n (factor n v))) v := by
    refine HasDerivAt.fun_sum (A := fun i z => p i * factor n z i) ?_
    intro i hi
    exact (factor_diff n v (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).const_mul _
  exact ((interpolant n p).hasDerivAt v).unique
    (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (interpolant_eval n p)))

theorem resized_origin (H : ZeroMeans n f) (hs : 0 < s) (hu : s ≤ 1) :
    resized n f s 0 = row n f s 0 := by
  rw [resized,translated,mul_zero,zero_add,interpolant_derivative]
  have he : mass n f s 0 = 0 := by simp [mass,prim]
  rw [he,mul_zero,zero_sub,neg_div,sub_neg_eq_add]
  change f 0 + firstMass n f s / s = _
  apply mul_left_cancel₀ hs.ne'
  rw [mul_add,mul_div_cancel₀ _ hs.ne',H.origin_equation hs hu]

theorem resized_value (H : ZeroMeans n f) (ht : 0 < t) (hv : t ≤ v) :
    pointPotential n f t v =
    f t - resized n f (t/v) v + phi n v * (resized n f (t/v) 0 - f 0) := by
  have h0 := ht.trans_le hv
  rw [resized_origin H (div_pos ht h0) ((div_le_one h0).mpr hv),pointPotential]
  congr 1
  unfold resized translated
  rw [div_mul_cancel₀ _ h0.ne',zero_add,interpolant_speed]
  have he : pairing n (mass n f (t/v)) (tangent n v) =
      v * pairing n (mass n f (t/v)) (dd n (factor n v)) := by
    simp only [pairing,tangent,Finset.mul_sum,mul_left_comm v]
  rw [potential,he]
  field_simp
  ring

def majorant (n : ℕ) (v : ℝ) :=
  ∑ j ∈ indices n, weight n j * |pointKernel n j v|

theorem majorant_cont (n : ℕ) : Continuous (majorant n) :=
  continuous_finsetSum _ (fun j _ => continuous_const.mul (pointKernel_cont n j).abs)

theorem remainder_abs (H : Normalized n f) (ht : 0 < t) (hv : v ∈ Icc t 1) :
    |remainderSum n f t (pointKernel n) v| ≤ majorant n v := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul,abs_mul, weight, mul_assoc, mul_comm (Kryakin.alpha n i),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (H.row_alpha ht hv (mem_indices.mp hi).2) (abs_nonneg _)) (abs_nonneg _)

def Site (n : ℕ) (u c : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Normalized n g → |g u - phi n u*g 0| ≤ phi n u+c

theorem propagate {c : ℝ} (ht : 0 < t) (hu : t ≤ u) (hv : u ≤ 1)
    (h : Site n u c) : Site n t (c + ∫ z in t..u, majorant n z) := by
  intro f H
  have hp := ht.trans_le hu
  let R := fun z => pointPotential n f t z - (phi n t - phi n z)*f 0
  let r := fun z => remainderSum n f t (pointKernel n) z - psi n z * diff n (t/z) f 0
  have hc : ContinuousOn R (Icc t u) := by
    have hh := H.potential_cont ht (w := tangent n) (fun i _ => tangent_cont n i)
    exact ((hh.add ((phi_smooth n).continuous.continuousOn.mul
      ((H.row_cont ht (Nat.zero_le n)).sub continuousOn_const))).sub
      ((continuousOn_const.sub (phi_smooth n).continuous.continuousOn).mul
      continuousOn_const)).mono (Icc_subset_Icc_right hv)
  have hd (z : ℝ) (hz : z ∈ Ioo t u) : HasDerivAt R (r z) z := by
    have ha := ((phi_smooth n).differentiable one_ne_zero z).hasDerivAt
    convert (H.scale_point_diff ht hz.1).fun_sub ((ha.const_sub (phi n t)).mul_const (f 0)) using 1
    unfold r psi
    ring
  have hi : IntervalIntegrable r volume t u := by
    have hr := (H.remainder_integral ht (hu.trans hv) (pointKernel_cont n)).1
    have hs := ((psi_cont n).continuousOn.mul (H.diff_cont ht)).intervalIntegrable_of_Icc
      (μ := volume) (hu.trans hv)
    exact (hr.sub hs).mono_set (by rw [uIcc_of_le hu,uIcc_of_le (hu.trans hv)]
                                   exact Icc_subset_Icc_right hv)
  have hh : |R u| ≤ (∫ z in t..u, majorant n z) + (phi n t-phi n u) := by
    have he : R t = 0 := by
      simp only [R,pointPotential,H.potential_start ht (tangent n),div_self ht.ne',H.origin_one]
      ring
    rw [← psi_integral, ← intervalIntegral.integral_add
      ((majorant_cont n).intervalIntegrable _ _) ((psi_cont n).intervalIntegrable _ _),
      ← sub_zero (R u),← he,← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hc hd hi]
    refine (intervalIntegral.abs_integral_le_integral_abs hu).trans
      (intervalIntegral.integral_mono_on hu hi.abs
        (((majorant_cont n).add (psi_cont n)).intervalIntegrable _ _) ?_)
    intro z hz
    have hz' : z ∈ Icc t 1 := ⟨hz.1,hz.2.trans hv⟩
    refine (abs_sub _ _).trans (add_le_add (remainder_abs H ht hz') ?_)
    rw [abs_mul,abs_of_nonneg (psi_nonneg n hz'.2)]
    exact mul_le_of_le_one_right (psi_nonneg n hz'.2)
      (H.step_zero (scale_mem ht hz').1.le (scale_mem ht hz').2)
  have hs := h _ (resized_normal H (div_pos ht hp) ((div_le_one hp).mpr hu))
  have he : f t - phi n t*f 0 =
      R u + (resized n f (t/u) u - phi n u * resized n f (t/u) 0) := by
    unfold R
    rw [resized_value H.toZeroMeans ht hu]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith only [hs,hh])

end Flow
end Whitney.Maximum
