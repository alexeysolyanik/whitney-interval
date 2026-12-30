import WhitneyLean
import WhitneyWork.MaximumReduction

/-! Scale formula of V7, §2, with a uniform integral estimate. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

open Real

variable {n j : ℕ} {f : ℝ → ℝ} {x y t : ℝ}

theorem order250 (h : 60 ≤ harmonicSum n) : 250 ≤ n := by
  by_contra! hu
  have hh := harmonic_mono hu.le
  linarith only [hh,h,harmonic_250.2]

theorem recip_le (hj : 0 < j) : recip j ≤ 1 :=
  (recip_anti (by decide : 0 < 1) hj).trans (by norm_num [recip])

theorem omit_two (s : Finset ℕ) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    (∑ k ∈ s, recip k) - 2 ≤ ∑ k ∈ (s.erase i).erase j, recip k := by
  linarith only [erase_sum_lower s i,erase_sum_lower (s.erase i) j,recip_le hi,recip_le hj]

theorem kernel_rate (hh : 60 ≤ harmonicSum n) (hj : j ∈ indices n)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : 58 * kernel n j v ≤ -deriv (kernel n j) v := by
  have he := omit_two (indices n) (mem_indices.mp hj).1 (show 0 < middle n by
    have := order250 hh; unfold middle; omega)
  rw [harmonic_indices] at he
  refine (mul_le_mul_of_nonneg_right ((show 58 ≤ harmonicSum n-2 by linarith).trans he)
    (kernel_nonneg _ _ hv.2)).trans ?_
  exact grid_decay (s := ((indices n).erase j).erase (middle n))
    (fun _ hi => (mem_indices.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).1)
    hv.1 hv.2

theorem point_area (hh : 60 ≤ harmonicSum n) (hj : j ∈ indices n) :
    (∫ v in (0:ℝ)..1, |pointKernel n j v|) ≤ 3/58 - kernel n j 1 := by
  have hs := kernel_smooth n j
  have ha := (area_and_moment hs (by simp [kernel]) (kernel_nonneg _ _ le_rfl)
    (s := 58) (fun _ hv => kernel_rate hh hj hv)).1
  have hk := (hs.continuous.intervalIntegrable (μ := volume) (0:ℝ) 1).const_mul (4:ℝ)
  have hp := (pointKernel_cont n j).intervalIntegrable (μ := volume) 0 1
  have h : (∫ v in (0:ℝ)..1, |pointKernel n j v|) ≤
      ∫ v in (0:ℝ)..1, 4*kernel n j v - pointKernel n j v := by
    refine intervalIntegral.integral_mono_on zero_le_one hp.abs (hk.sub hp) ?_
    intro v hv
    have hv' := kernel_nonneg n j hv.2
    have hd : deriv (kernel n j) v ≤ 0 := by linarith [kernel_rate hh hj hv]
    unfold pointKernel
    exact abs_le.mpr ⟨by linarith,by linarith [mul_nonpos_of_nonneg_of_nonpos hv.1 hd]⟩
  rw [intervalIntegral.integral_sub hk hp,intervalIntegral.integral_const_mul,point_integral] at h
  linarith

theorem point_term (H : Normalized n f) (hh : 60 ≤ harmonicSum n)
    (ht : 0 < t) (ht' : t ≤ 1) (hj : j ∈ indices n) :
    |slope n j * ∫ v in t..1, pointKernel n j v * row n f (t/v) j| ≤
      weight n j * (3/58 - kernel n j 1) := by
  have hj' := (mem_indices.mp hj).2
  have he := compare_integrals ht' (pointKernel_cont n j) (pointKernel_cont n j).abs
    (H.row_cont ht hj') (fun _ _ => le_rfl) (fun _ hv => H.row_alpha ht hv hj')
  have hi := (pointKernel_cont n j).abs.intervalIntegrable (μ := volume)
  have hl := point_area hh hj
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t 1)] at hl
  have h0 : 0 ≤ ∫ v in (0:ℝ)..t, |pointKernel n j v| :=
    intervalIntegral.integral_nonneg ht.le fun _ _ => abs_nonneg _
  have hu : (∫ v in t..1, |pointKernel n j v|) ≤ 3/58 - kernel n j 1 := by
    exact (le_add_of_nonneg_left h0).trans hl
  rw [abs_mul, weight, mul_assoc, mul_left_comm (Kryakin.alpha n j)]
  exact mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left hu (alpha_bounds n j).1)) (abs_nonneg _)

theorem scale_estimate (H : Normalized n f) (hh : 60 ≤ harmonicSum n)
    (ht : 0 < t) (ht' : t ≤ 1) :
    |f t - phi n t * f 0| ≤ phi n t + 54/1000 := by
  have hn := order250 hh
  have h3 : 3 ≤ n := by omega
  have h₀ : |∫ v in t..1, psi n v*diff n (t/v) f 0| ≤ phi n t := by
    have he := compare_integrals (a := 1) ht' (psi_cont n) (psi_cont n) (H.diff_cont ht)
      (fun _ hv => (abs_of_nonneg (psi_nonneg n hv.2)).le)
      (fun _ hv => H.step_zero (scale_mem ht hv).1.le (scale_mem ht hv).2)
    rwa [psi_integral,phi_one h3,sub_zero,one_mul] at he
  have h₁ : |row n f t 1 / n| ≤ Kryakin.alpha n 1 / n := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right
      (H.fixed_alpha (origin_fits ht ht' (show 1 ≤ n by omega))) (Nat.cast_nonneg _)
  let Z := ∑ j ∈ indices n, slope n j *
      ∫ v in t..1, pointKernel n j v * row n f (t/v) j
  have hs : |Z| ≤ (∑ j ∈ indices n, weight n j) * (3/58) -
        ∑ j ∈ indices n, weight n j * kernel n j 1 := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [← mul_sub]
    exact point_term H hh ht ht' hj
  have hm := H.scale_point h3 ht ht'
  simp only [mul_sub] at hm
  have hi : IntervalIntegrable (fun v => psi n v * diff n (t/v) f 0) volume t 1 :=
    ((psi_cont n).continuousOn.mul (H.diff_cont ht)).intervalIntegrable_of_Icc ht'
  rw [intervalIntegral.integral_sub (((psi_cont n).intervalIntegrable t 1).mul_const (f 0)) hi,
    intervalIntegral.integral_mul_const,psi_integral,phi_one h3,sub_zero] at hm
  have ha : f t - phi n t * f 0 = Z - row n f t 1 / n -
      ∫ v in t..1, psi n v * diff n (t/v) f 0 := by
    unfold Z; linarith only [hm]
  rw [ha]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  linarith only [hs,h₀,h₁,endpoint_sum h3,weight_large hn]

end Whitney.Maximum
