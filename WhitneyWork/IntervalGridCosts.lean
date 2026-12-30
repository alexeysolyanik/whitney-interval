import WhitneyLean
import WhitneyWork.IntervalWeightedGrid

/-! The two scalar costs in Appendix B. For the remainder cost omit
coordinate zero of the original kernel before adding the corrections. -/
open scoped Interval
open Set MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow.TwoGrids

variable {n : ℕ} {f : ℝ → ℝ} {a b t : ℝ}

def original (n : ℕ) (pair : Bool) (i : ℕ) (u : ℝ) :=
  if i = 0 ∧ pair = false then 0 else base n i u

def target (n : ℕ) (pair : Bool) (f : ℝ → ℝ) (t : ℝ) :=
  if pair then f t-phi n t*f 0 else rem n f t

def combined (n : ℕ) (pair : Bool) (t : ℝ) (i : ℕ) (u : ℝ) :=
  original n pair i u + totalChange n t i u

def cost (n : ℕ) (pair : Bool) (t : ℝ) :=
  Kryakin.alpha n 1 / n + priceIntegral n t 1 (combined n pair t) +
    priceIntegral n 1 2 (totalChange n t)

theorem original_regular (n : ℕ) (pair : Bool) (t : ℝ) :
    Regular n t (original n pair) := by
  intro i _
  unfold original
  by_cases h : i=0 ∧ pair=false
  · simp only [ite_eq_left h]; exact continuousOn_const
  · simp only [ite_eq_right h]; exact (base_cont n i).continuousOn

theorem combined_regular (n : ℕ) (pair : Bool) (ht : 0 < t) :
    Regular n t (combined n pair t) :=
  fun i hi => (original_regular n pair t i hi).add (regular_total ht n i hi)

theorem corrected_integral (H : ZeroMeans n f) (hn : 3 ≤ n) (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ r in t..1, corrected n f t r) =
      (f t-phi n t*f 0)+row n f t 1/n := by
  let V := fun r => pointPotential n f t r + phi n r * f 0
  have hc : ContinuousOn V (Icc t 1) :=
    ((val_cont H ht le_rfl ht').add ((phi_smooth n).continuous.continuousOn.mul
      ((av_cont H ht le_rfl ht' (Nat.zero_le n)).sub continuousOn_const))).add
      ((phi_smooth n).continuous.continuousOn.mul continuousOn_const)
  have hd (r : ℝ) (hr : r ∈ Ioo t 1) :
      HasDerivAt V (corrected n f t r) r := by
    have hg := ((phi_smooth n).differentiable one_ne_zero r).hasDerivAt
    convert (H.scale_point_diff ht hr.1).fun_add (hg.mul_const (f 0)) using 1
    unfold corrected kernelTerm psi
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht' hc hd
    ((corrected_cont H ht le_rfl ht').intervalIntegrable_of_Icc ht')]
  simp only [V,pointPotential,H.point_end (by omega : 0<n) ht ht',phi_one hn,zero_mul,add_zero,
    H.potential_start ht (tangent n),div_self ht.ne',H.origin_one]
  ring

theorem original_eq (n : ℕ) (f : ℝ → ℝ) (t r : ℝ) :
    eval n f t (original n false) r = corrected n f t r + kernelTerm n f t r := by
  rw [corrected,sub_add_cancel,eval,split_indices]
  have he : original n false 0 r = 0 := by simp [original]
  rw [he,zero_mul,add_zero,remainderSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (mem_indices.mp hi).1.ne'
  simp [original,base,observe,component,h,mul_assoc]

theorem original_integral (H : ZeroMeans n f) (hn : 3 ≤ n) (ht : 0 < t) (ht' : t ≤ 1)
    (pair : Bool) :
    (∫ u in t..1, eval n f t (original n pair) u) =
      target n pair f t+row n f t 1/n := by
  cases pair with
  | true =>
    have he : eval n f t (original n true) = corrected n f t := by
      funext r
      rw [base_eq]
      simp [eval,observe,original]
    rw [he]
    exact corrected_integral H hn ht ht'
  | false =>
    simp only [original_eq,target,Bool.false_eq_true,ite_false,rem]
    have hh : ContinuousOn (kernelTerm n f t) (Icc t 1) := (psi_cont n).continuousOn.mul (H.diff_cont ht)
    rw [intervalIntegral.integral_add
      ((corrected_cont H ht le_rfl ht').intervalIntegrable_of_Icc ht')
      (hh.intervalIntegrable_of_Icc ht'),corrected_integral H hn ht ht']
    ring

theorem combined_integral (H : ZeroMeans n f) (hn : 3 ≤ n) (ht : 0 < t) (ht' : t ≤ 1)
    (pair : Bool) :
    (∫ u in t..1, eval n f t (combined n pair t) u) +
    (∫ u in (1:ℝ)..2, eval n f t (totalChange n t) u) =
      target n pair f t + row n f t 1/n := by
  have hi := eval_cont H ht ht' (regular_total ht n)
  have h₀ := (hi.mono (Icc_subset_Icc_right (by norm_num : (1:ℝ) ≤ 2))).intervalIntegrable_of_Icc
    (μ:=volume) ht'
  have h₁ := (hi.mono (Icc_subset_Icc_left ht')).intervalIntegrable_of_Icc
    (μ:=volume) (show (1:ℝ) ≤ 2 by norm_num)
  have h₂ := ((eval_cont H ht ht' (original_regular n pair t)).mono
    (Icc_subset_Icc_right (by norm_num : (1:ℝ) ≤ 2))).intervalIntegrable_of_Icc (μ:=volume) ht'
  have he : eval n f t (combined n pair t) = fun u => eval n f t (original n pair) u +
      eval n f t (totalChange n t) u := by
    funext u
    simp only [eval,combined,add_mul,Finset.sum_add_distrib]
  rw [he,intervalIntegral.integral_add h₂ h₀,add_assoc,
    intervalIntegral.integral_add_adjacent_intervals h₀ h₁,total_zero H ht ht',add_zero,
    original_integral H hn ht ht']

theorem estimate (H : Normalized n f) (hn : 3 ≤ n) (ht : 0 < t) (ht' : t ≤ 1) (pair : Bool) :
    |target n pair f t| ≤ cost n pair t := by
  have h₀ := integral_bound H ht ht' le_rfl ht' (by norm_num) (combined_regular n pair ht)
  have h₁ := integral_bound H ht ht' ht' (show (1:ℝ) ≤ 2 by norm_num) le_rfl (regular_total ht n)
  have h := (abs_add_le _ _).trans (add_le_add h₀ h₁)
  rw [combined_integral H.toZeroMeans hn ht ht'] at h
  have hr : |row n f t 1 / n| ≤ Kryakin.alpha n 1 / n := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
    exact div_le_div_of_nonneg_right (H.fixed_alpha (origin_fits ht ht' (by omega))) (Nat.cast_nonneg _)
  have hp := abs_sub (target n pair f t+row n f t 1/n) (row n f t 1/n)
  rw [add_sub_cancel_right] at hp
  unfold cost
  linarith only [h,hr,hp]

theorem pointP (hn : 3 ≤ n) (ht : 0 < t) (ht' : t ≤ 1) (h : cost n true t ≤ phi n t+a) :
    Site n t a :=
  fun _ H => (estimate H hn ht ht' true).trans h

theorem pointR (hn : 3 ≤ n) (ht : 0 < t) (ht' : t ≤ 1) (h : cost n false t ≤ b) :
    RSite n t b :=
  fun _ H => (estimate H hn ht ht' false).trans h

end Whitney.Maximum.Flow.TwoGrids
