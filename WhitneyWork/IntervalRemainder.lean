import WhitneyLean
import WhitneyWork.MaximumPropagate

/-! Propagation for the remainder alone. The scale difference term cancels
before the triangle inequality is used. -/
open scoped Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

variable {n : ℕ} {f : ℝ → ℝ} {a b s t u c : ℝ}

def kernelTerm (n : ℕ) (f : ℝ → ℝ) (t z : ℝ) := psi n z * diff n (t/z) f 0
def rem (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :=
  f t - phi n t * f 0 + ∫ z in t..1, kernelTerm n f t z
def RSite (n : ℕ) (u c : ℝ) := ∀ g : ℝ → ℝ, Normalized n g → |rem n g u| ≤ c

theorem resized_diff (n : ℕ) (f : ℝ → ℝ) (s z : ℝ) :
    diff n z (resized n f s) 0 = diff n (s*z) f 0 := by
  let P := interpolant n (mass n f s)
  have hd : (derivative P).degree < (n : WithBot ℕ) := by
    by_cases hz : P = 0
    · simp [hz]
    exact (degree_derivative_lt hz).trans_le (interpolant_degree n _)
  have hq := (degree_smul_le s⁻¹ (derivative P)).trans_lt hd
  have he : resized n f s = fun v => f (s*v+0) - (s⁻¹ • derivative P).eval v := by
    funext v
    unfold resized translated
    simp [P,div_eq_mul_inv,mul_comm]
  rw [he,diff_sub_polynomial n z 0 _ hq,diff_comp_affine,mul_zero,zero_add]

theorem term_int (H : Normalized n f) (ht : 0 < t) (ha : t ≤ a) (hb : a ≤ b) (hu : b ≤ 1) :
    IntervalIntegrable (kernelTerm n f t) volume a b := by
  exact (((psi_cont n).continuousOn.mul (H.diff_cont ht)).mono
    (Icc_subset_Icc ha hu)).intervalIntegrable_of_Icc hb

theorem split_rem (H : Normalized n f) (ht : 0 < t) (hu : t ≤ u) (hv : u ≤ 1) :
    rem n f t = rem n (resized n f (t/u)) u +
      ∫ z in t..u, remainderSum n f t (pointKernel n) z := by
  have hp := ht.trans_le hu
  let R := fun z => pointPotential n f t z - (phi n t - phi n z)*f 0
  let r := fun z => remainderSum n f t (pointKernel n) z - kernelTerm n f t z
  have hc : ContinuousOn R (Icc t u) := by
    have hh := H.potential_cont ht (w := tangent n) (fun i _ => tangent_cont n i)
    exact ((hh.add ((phi_smooth n).continuous.continuousOn.mul
      ((H.row_cont ht (Nat.zero_le n)).sub continuousOn_const))).sub
      ((continuousOn_const.sub (phi_smooth n).continuous.continuousOn).mul
      continuousOn_const)).mono (Icc_subset_Icc_right hv)
  have hd (z : ℝ) (hz : z ∈ Ioo t u) : HasDerivAt R (r z) z := by
    have ha := ((phi_smooth n).differentiable one_ne_zero z).hasDerivAt
    convert (H.scale_point_diff ht hz.1).fun_sub ((ha.const_sub (phi n t)).mul_const (f 0)) using 1
    unfold r kernelTerm psi
    ring
  have hr := (H.remainder_integral ht (hu.trans hv) (pointKernel_cont n)).1.mono_set
    (show uIcc t u ⊆ uIcc t 1 by
      rw [uIcc_of_le hu,uIcc_of_le (hu.trans hv)]
      exact Icc_subset_Icc_right hv)
  have hi := term_int H ht le_rfl hu hv
  have hj := term_int H ht hu hv le_rfl
  have hzero : R t = 0 := by
    simp only [R,pointPotential,H.potential_start ht (tangent n),div_self ht.ne',H.origin_one]
    ring
  have he : (∫ z in t..u, r z) = R u - R t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hc hd (hr.sub hi)
  have hz : kernelTerm n (resized n f (t/u)) u = kernelTerm n f t := by
    funext z
    unfold kernelTerm
    rw [resized_diff,← mul_div_assoc,div_mul_cancel₀ _ hp.ne']
  rw [hzero,sub_zero] at he
  unfold r R at he
  rw [intervalIntegral.integral_sub hr hi,resized_value H.toZeroMeans ht hu] at he
  unfold rem
  rw [hz,← intervalIntegral.integral_add_adjacent_intervals hi hj]
  linarith only [he]

theorem propagate_remainder (ht : 0 < t) (hu : t ≤ u) (hv : u ≤ 1) (h : RSite n u c) :
    RSite n t (c + ∫ z in t..u, majorant n z) := by
  intro f H
  rw [split_rem H ht hu hv]
  refine (abs_add_le _ _).trans (add_le_add
    (h _ (resized_normal H (div_pos ht (ht.trans_le hu)) ((div_le_one (ht.trans_le hu)).mpr hu))) ?_)
  have hr := (H.remainder_integral ht (hu.trans hv) (pointKernel_cont n)).1.mono_set
    (show uIcc t u ⊆ uIcc t 1 by
      rw [uIcc_of_le hu,uIcc_of_le (hu.trans hv)]
      exact Icc_subset_Icc_right hv)
  exact (intervalIntegral.abs_integral_le_integral_abs hu).trans
    (intervalIntegral.integral_mono_on hu hr.abs ((majorant_cont n).intervalIntegrable _ _)
      (fun z hz => remainder_abs H ht ⟨hz.1,hz.2.trans hv⟩))

theorem site_of_remainder (hn : 3 ≤ n) (ht : 0 < t) (hu : t ≤ 1)
    (h : RSite n t c) : Site n t c := by
  intro f H
  have hh : |∫ z in t..1, kernelTerm n f t z| ≤ phi n t := by
    refine (intervalIntegral.abs_integral_le_integral_abs hu).trans ?_
    have he : (∫ z in t..1, psi n z) = phi n t := by rw [psi_integral,phi_one hn,sub_zero]
    rw [← he]
    refine intervalIntegral.integral_mono_on hu (term_int H ht le_rfl hu le_rfl).abs
      ((psi_cont n).intervalIntegrable _ _) ?_
    intro z hz
    unfold kernelTerm
    rw [abs_mul,abs_of_nonneg (psi_nonneg n hz.2)]
    exact mul_le_of_le_one_right (psi_nonneg n hz.2)
      (H.step_zero (scale_mem ht hz).1.le (scale_mem ht hz).2)
  have hi := h _ H
  unfold rem at hi
  rw [add_comm]
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp hi).1,(abs_le.mp hh).2],
    by linarith [(abs_le.mp hi).2,(abs_le.mp hh).1]⟩)

theorem initial (hn : 3 ≤ n) : RSite n 1 (Kryakin.alpha n 1 / n) := by
  intro g H
  have he := H.scale_point hn zero_lt_one le_rfl
  have ha := H.row_alpha zero_lt_one (show (1:ℝ) ∈ Icc 1 1 from ⟨le_rfl,le_rfl⟩)
    (show 1 ≤ n by omega)
  simp only [one_div,inv_one] at ha
  simp only [intervalIntegral.integral_same, mul_zero, Finset.sum_const_zero,add_zero,zero_sub] at he
  rw [rem,intervalIntegral.integral_same,add_zero,phi_one hn,zero_mul,sub_zero,he,abs_neg,
    abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact div_le_div_of_nonneg_right ha (Nat.cast_nonneg n)

theorem site_step {h c₀ : ℝ} (ht : 0 < t) (hu : t ≤ u) (hv : u ≤ 1) (hs : Site n u c)
    (hc : Site n t c₀) (hcost : (∫ z in t..u, majorant n z) ≤ h) :
    Site n t (min c₀ (c+h)) := by
  intro g H
  rw [add_min]
  exact le_min (hc g H) ((propagate ht hu hv hs g H).trans
    (by linarith only [hcost]))

theorem remainder_step {h c₀ : ℝ} (ht : 0 < t) (hu : t ≤ u) (hv : u ≤ 1) (hs : RSite n u c)
    (hc : RSite n t c₀) (hcost : (∫ z in t..u, majorant n z) ≤ h) :
    RSite n t (min c₀ (c+h)) := by
  intro g H
  exact le_min (hc g H) ((propagate_remainder ht hu hv hs g H).trans
    (add_le_add_right hcost _))

theorem phi_decrease (n : ℕ) (h : a ≤ b) (hb : b ≤ 1) : phi n b ≤ phi n a := by
  apply sub_nonneg.mp
  rw [← psi_integral]
  exact intervalIntegral.integral_nonneg h (fun x hx => psi_nonneg n (hx.2.trans hb))

theorem tail_remainder (h : RSite n a c) (hb : 0 < b) (hle : b ≤ a) (ha : a ≤ 1)
    {d : ℝ} (hd : c + (∫ z in t..a, majorant n z) ≤ d) (ht : t ≤ b) :
    RSite n b d := by
  have hi : 0 ≤ ∫ z in t..b, majorant n z := by
    refine intervalIntegral.integral_nonneg ht (fun x _ => ?_)
    exact Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (alpha_bounds n i).1 (abs_nonneg _)) (abs_nonneg _)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((majorant_cont n).intervalIntegrable t b) ((majorant_cont n).intervalIntegrable b a)] at hd
  exact fun g H => (propagate_remainder hb hle ha h g H).trans (by linarith only [hi,hd])

theorem two_points (H : Normalized n f) (h₀ : |f 0| ≤ 1)
    (hab : a ≤ b) (hb : b ≤ 1) (ha : Site n a s) (hc : Site n b c) :
    |f a-f b| ≤ 2*phi n a + s + c := by
  have h := sub_nonneg.mpr (phi_decrease n hab hb)
  have he := mul_le_of_le_one_right h h₀
  rw [← abs_of_nonneg h,← abs_mul,abs_of_nonneg h] at he
  have hs := ha f H
  have ht := hc f H
  rw [abs_le] at he hs ht ⊢
  constructor <;> linarith only [he,hs,ht]

theorem far_pair (hn : 3 ≤ n) (H : Normalized n f) (h₀ : |f 0| ≤ 1)
    (ht : 0 < t) (ha : t ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hr : ∀ z ∈ Icc t 1, RSite n z c) :
    |f a-f b| ≤ 2*phi n t + 2*c := by
  have hi := hab.trans hb
  have h₁ := site_of_remainder hn (ht.trans_le ha) hi (hr a ⟨ha,hi⟩)
  have h₂ := site_of_remainder hn (ht.trans_le (ha.trans hab)) hb (hr b ⟨ha.trans hab,hb⟩)
  exact (two_points H h₀ hab hb h₁ h₂).trans (by linarith only [phi_decrease n ha hi])

end Whitney.Maximum.Flow

