import WhitneyLean
import WhitneyWork.MaximumTail

/-! Quantitative estimate of the remainder of the scale identity.
We integrate the positive part up to 2/s and keep the signed integral
on the entire remaining segment. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

open Real

variable {n j : ℕ} {s z u t : ℝ}

theorem order_of_nine (h : 9 ≤ harmonicSum n) : 250 ≤ n := by
  by_contra! hu
  linarith only [harmonic_mono hu.le,h,harmonic_250.2]

def decayCost (u : ℝ) : ℝ := 39/100 + max (1-u) 0 / (1+u)

theorem decayCost_nonneg (hu : 0 ≤ u) : 0 ≤ decayCost u := by unfold decayCost; positivity

theorem upper_primitive (n j : ℕ) (hs : 5 ≤ s)
    (hs' : s = ∑ i ∈ ((indices n).erase j).erase (middle n), recip i)
    (hz : z ∈ Icc (0:ℝ) 1) :
    s*(∫ v in (0:ℝ)..z, kernel n j v) ≤ 1 - exp (-s*z) := by
  have hc : Continuous (fun v : ℝ => exp (-s*v)) := by fun_prop
  have hd (v : ℝ) : HasDerivAt (fun t => -exp (-s*t)) (s*exp (-s*v)) v := by
    convert (((hasDerivAt_id' v).const_mul (-s)).exp).neg using 1;ring
  have he := intervalIntegral.integral_mono_on hz.1
    ((kernel_smooth n j).continuous.intervalIntegrable (μ := volume) 0 z)
    (hc.intervalIntegrable _ _) (fun _ hv => kernel_exp_upper n j hs' (hv.2.trans hz.2))
  refine (mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ s)).trans ?_
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      ((hc.intervalIntegrable _ _).const_mul s),mul_zero,Real.exp_zero]
  linarith

theorem positive_part (n j : ℕ) (hs : 5 ≤ s)
    (hs' : s = ∑ i ∈ ((indices n).erase j).erase (middle n), recip i)
    (hz : z ∈ Icc (0:ℝ) (2/s)) :
    s*(∫ v in z..1, max (pointKernel n j v) 0) ≤ exp (-2)+(1-s*z)*exp (-s*z) := by
  have hp : 0 < s := by linarith
  have h2 : 2/s ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hc : Continuous (fun v => (2-s*v)*exp (-s*v)) := by fun_prop
  have hd (v : ℝ) : HasDerivAt
      (fun t => (s*t-1)*exp (-s*t)) (s*((2-s*v)*exp (-s*v))) v := by
    convert ((((hasDerivAt_id' v).const_mul s).sub_const 1).fun_mul
      ((hasDerivAt_id' v).const_mul (-s)).exp) using 1
    ring
  have hk : Continuous (fun t => max (pointKernel n j t) 0) :=
    (pointKernel_cont n j).max continuous_const
  have ht : (∫ v in 2/s..1, max (pointKernel n j v) 0) = 0 := by
    have he : (∫ v in 2/s..1, max (pointKernel n j v) 0) =
        ∫ _ in 2/s..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le h2] at hv
      exact max_eq_right (pointKernel_vanish n j hs hs' hv)
    simpa using he
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hk.intervalIntegrable z (2/s)) (hk.intervalIntegrable _ 1),ht,add_zero]
  have he : (∫ v in z..2/s, max (pointKernel n j v) 0) ≤
      ∫ v in z..2/s, (2-s*v)*exp (-s*v) := by
    refine intervalIntegral.integral_mono_on hz.2 (hk.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) ?_
    intro v hv
    have hh : v ∈ Icc (0:ℝ) 1 := ⟨hz.1.trans hv.1,hv.2.trans h2⟩
    have h0 : 0 ≤ 2-s*v := by linarith [(le_div_iff₀ hp).mp hv.2]
    exact max_le ((pointKernel_upper n j hs' hh).trans (mul_le_mul_of_nonneg_left
      (kernel_exp_upper n j hs' hh.2) h0)) (mul_nonneg h0 (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left he hp.le).trans ?_
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      ((hc.intervalIntegrable _ _).const_mul s),neg_mul s (2/s),mul_div_cancel₀ _ hp.ne']
  linarith

theorem tail_point_integral (n j : ℕ) (z : ℝ) :
    (∫ v in z..1, pointKernel n j v) =
      kernel n j 1 - z*kernel n j z + ∫ v in z..1, kernel n j v := by
  have hd (v : ℝ) :
      HasDerivAt (fun r => r*kernel n j r) (pointKernel n j v - kernel n j v) v := by
    convert (hasDerivAt_id' v).fun_mul
      (((kernel_smooth n j).differentiable one_ne_zero v).hasDerivAt) using 1
    unfold pointKernel;ring
  have hi := (pointKernel_cont n j).intervalIntegrable (μ := volume) z 1
  have hk := (kernel_smooth n j).continuous.intervalIntegrable (μ := volume) z 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := z) (b := 1)
    (fun v _ => hd v) (hi.sub hk)
  rw [intervalIntegral.integral_sub hi hk,one_mul] at he
  linarith

theorem area_from (n j : ℕ) (hs : 5 ≤ s)
    (hs' : s = ∑ i ∈ ((indices n).erase j).erase (middle n), recip i)
    (hz : z ∈ Icc (0:ℝ) (2/s)) :
    s*((∫ v in z..1, |pointKernel n j v|)+kernel n j 1) ≤
      39/100 + (1-s*z)*exp (-s*z) := by
  have hp : 0 < s := by linarith
  have hz1 : z ∈ Icc (0:ℝ) 1 := ⟨hz.1,hz.2.trans ((div_le_one hp).mpr (by linarith))⟩
  have hpos := positive_part n j hs hs' hz
  have hi := (pointKernel_cont n j).intervalIntegrable (μ := volume) z 1
  have hk : Continuous (fun v => max (pointKernel n j v) 0) := (pointKernel_cont n j).max continuous_const
  have he : (∫ v in z..1, |pointKernel n j v|) =
      2*(∫ v in z..1, max (pointKernel n j v) 0) - ∫ v in z..1, pointKernel n j v := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hk.intervalIntegrable _ _).const_mul _) hi]
    apply intervalIntegral.integral_congr
    intro v _
    rcases le_total (pointKernel n j v) 0 with h|h
    · simp [max_eq_right h,abs_of_nonpos h]
    · simp only [max_eq_left h,abs_of_nonneg h]; ring
  have hh := kernel_area_lower (n := n) (j := j) (z := 1) ⟨zero_le_one,le_rfl⟩ hs hs'
  have hv := (kernel_smooth n j).continuous.intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hv 0 z) (hv z 1),mul_one] at hh
  have h₀ : exp (-s) ≤ 1/100 := by
    refine (Real.exp_le_exp.mpr (show -s ≤ -4 + -1 by linarith)).trans ?_
    rw [exp_add]
    exact (mul_le_mul exp_neg_four_upper exp_neg_one_upper (exp_pos _).le
      (by norm_num)).trans (by norm_num)
  rw [he,tail_point_integral]
  linarith only [hpos,hh,h₀,upper_primitive n j hs hs' hz1,exp_neg_two_upper,
    mul_le_mul_of_nonneg_left (kernel_exp_upper n j hs' hz1.2) (mul_nonneg hp.le hz.1)]


theorem price_from (hu : 0 ≤ u) (hv : u ≤ z ∨ 1 ≤ z) :
    (1-z)*exp (-z) ≤ max (1-u) 0 / (1+u) := by
  rcases le_or_gt 1 z with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le).trans (by positivity)
  have he : u ≤ z := hv.resolve_right (not_le.mpr h)
  have ha : exp (-z) ≤ 1/(1+u) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp z])
  have hb : 1-z ≤ max (1-u) 0 := (by linarith : 1-z ≤ 1-u).trans (le_max_left _ _)
  exact (mul_le_mul hb ha (exp_pos _).le (le_max_right _ _)).trans (by rw [mul_one_div])

theorem variable_area (hh : 9 ≤ harmonicSum n) (hj : j ∈ indices n)
    (ht : 0 < t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 887/1000*harmonicSum n*t) :
    (∫ v in t..1, |pointKernel n j v|) ≤ decayCost u / (799/100) - kernel n j 1 := by
  let s := ∑ i ∈ ((indices n).erase j).erase (middle n), recip i
  have hs : harmonicSum n - 1 - 1/125 ≤ s := by
    have h := erase_sum_lower (indices n) j
    rw [harmonic_indices] at h
    unfold s
    linarith only [h,erase_sum_lower ((indices n).erase j) (middle n),
      middle_large (order_of_nine hh),recip_le (mem_indices.mp hj).1]
  have hs' : 799/100 ≤ s := by linarith
  have hp : 0 < s := by linarith
  let z := min t (2/s)
  have hz : z ∈ Icc (0:ℝ) (2/s) := ⟨le_min ht.le (by positivity),min_le_right _ _⟩
  have hz' : z ≤ t := min_le_left _ _
  have hv : u ≤ s*z ∨ 1 ≤ s*z := by
    unfold z
    rcases le_total t (2/s) with h|h
    · rw [min_eq_left h]
      exact Or.inl (hu'.trans (mul_le_mul_of_nonneg_right (by linarith) ht.le))
    · rw [min_eq_right h,mul_div_cancel₀ _ hp.ne']
      exact Or.inr (by norm_num)
  have hb := area_from n j (s := s) (by linarith) rfl hz
  have he := price_from hu hv
  rw [neg_mul] at hb
  have ha : 0 ≤ ∫ v in z..t, |pointKernel n j v| :=
    intervalIntegral.integral_nonneg hz' fun _ _ => abs_nonneg _
  have hi := (pointKernel_cont n j).abs.intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi z t) (hi t 1)] at hb
  have h0 : 0 ≤ (∫ v in t..1, |pointKernel n j v|) + kernel n j 1 :=
    add_nonneg (intervalIntegral.integral_nonneg ht' fun _ _ => abs_nonneg _)
      (kernel_nonneg _ _ le_rfl)
  rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0:ℝ) < 799/100)]
  unfold decayCost
  linarith only [hb,he,mul_nonneg hp.le ha,mul_le_mul_of_nonneg_right hs' h0]

end Whitney.Maximum
