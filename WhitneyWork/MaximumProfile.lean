import WhitneyLean
import WhitneyWork.MaximumArea

open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

open Real

variable {n j : ℕ} {f : ℝ → ℝ} {a x y t : ℝ}

def allowance (a : ℝ) : ℝ := 129/1000 * decayCost (887/1000*a)

theorem priced_term (H : Normalized n f) (hh : 9 ≤ harmonicSum n)
    (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ harmonicSum n*t) (hj : j ∈ indices n) :
    |slope n j * ∫ v in t..1, pointKernel n j v * row n f (t/v) j| ≤
      weight n j * (decayCost (887/1000*a) / (799/100) - kernel n j 1) := by
  have hj' := (mem_indices.mp hj).2
  have he := compare_integrals ht' (pointKernel_cont n j) (pointKernel_cont n j).abs
    (H.row_cont ht hj') (fun _ _ => le_rfl) (fun _ hv => H.row_alpha ht hv hj')
  have hu := variable_area hh hj ht ht' (by positivity : 0 ≤ 887/1000*a)
    (by linarith only [ha'])
  rw [abs_mul, weight, mul_assoc, mul_left_comm (Kryakin.alpha n j)]
  exact mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left hu (alpha_bounds n j).1)) (abs_nonneg _)

theorem priced_scale (H : Normalized n f) (hh : 9 ≤ harmonicSum n)
    (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ harmonicSum n*t) :
    |f t - phi n t * f 0| ≤ phi n t + allowance a := by
  have hn := order_of_nine hh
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
  have hs : |Z| ≤ (∑ j ∈ indices n, weight n j) * (decayCost (887/1000*a) / (799/100)) -
        ∑ j ∈ indices n, weight n j * kernel n j 1 := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [← mul_sub]
    exact priced_term H hh ht ht' ha ha' hj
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
  unfold allowance
  have hc := decayCost_nonneg (by positivity : 0 ≤ 887/1000*a)
  linarith only [hs,h₀,h₁,endpoint_sum h3,hc,mul_le_mul_of_nonneg_right (weight_large hn) hc]

end Whitney.Maximum
