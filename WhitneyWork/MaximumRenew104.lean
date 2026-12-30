import WhitneyLean
import WhitneyWork.MaximumProducts104
import WhitneyWork.MaximumAway

/-! A gain from deleting the start of the integral. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

open Real
open Shift
namespace Mid
variable {n j : ℕ} {f : ℝ → ℝ} {a b s z u x y t : ℝ}

def allowance (a : ℝ) : ℝ := 2841/10000 - 19/100 * gain (min a 1)

theorem priced_term (H : Normalized n f) (G : Good n)
    (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ harmonicSum n*t) (hj : j ∈ indices n) :
    |slope n j * ∫ v in t..1, pointKernel n j v * row n f (t/v) j| ≤
      weight n j * ((∫ v in (0:ℝ)..1, |pointKernel n j v|) - gain (min a 1) / harmonicSum n) := by
  have hj' := (mem_indices.mp hj).2
  have he := compare_integrals ht' (pointKernel_cont n j) (pointKernel_cont n j).abs
    (H.row_cont ht hj') (fun _ _ => le_rfl) (fun _ hv => H.row_alpha ht hv hj')
  have hu := saved G j (show min a 1 ∈ Icc (0:ℝ) 1 from
    ⟨le_min ha zero_le_one,min_le_right _ _⟩) ht' ((min_le_left _ _).trans ha')
  rw [abs_mul, weight, mul_assoc, mul_left_comm (Kryakin.alpha n j)]
  exact mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left hu (alpha_bounds n j).1)) (abs_nonneg _)

theorem priced_scale (H : Normalized n f) (G : Good n)
    (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ harmonicSum n*t) :
    |f t - phi n t * f 0| ≤ phi n t + allowance a := by
  have h3 : 3 ≤ n := by have := G.hn; omega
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
  have hs : |Z| ≤ initial n - (∑ j ∈ indices n, weight n j) * (gain (min a 1) / harmonicSum n) -
        ∑ j ∈ indices n, weight n j * kernel n j 1 := by
    unfold initial
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    exact (priced_term H G ht ht' ha ha' hj).trans (by exact le_of_eq (by ring))
  have hg := gain_range (show min a 1 ∈ Icc (0:ℝ) 1 from
    ⟨le_min ha zero_le_one,min_le_right _ _⟩)
  have hc : initial n - (∑ j ∈ indices n, weight n j) * (gain (min a 1) / harmonicSum n)
      ≤ allowance a := by
    unfold allowance
    rw [mul_div_left_comm]
    have h₃ := mul_le_mul_of_nonneg_left G.budget (sub_nonneg.mpr hg.2)
    have h₄ := mul_le_mul_of_nonneg_left G.net hg.1
    linarith only [h₃,h₄]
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
  linarith only [hs,h₀,h₁,endpoint_sum h3,hc]

theorem phi_price (G : Good n) (hx : x ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (ha' : a ≤ harmonicSum n*x) : phi n x ≤ decay (995/1000*a) := by
  have he := erase_sum_lower (indices n) (middle n)
  rw [harmonic_indices] at he
  have hh := G.lo
  have hs : (995/1000)*harmonicSum n ≤ ∑ j ∈ (indices n).erase (middle n), recip j := by
    linarith only [hh,he,middle_104 G.hn]
  refine (grid_exponential (s := (indices n).erase (middle n))
    (fun _ hi => (mem_indices.mp (Finset.mem_of_mem_erase hi)).1) hx.2).trans ?_
  exact (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hs hx.1,ha'] :
    -(∑ j ∈ (indices n).erase (middle n), recip j)*x ≤ -(995/1000*a))).trans (exp_bound (by positivity))

def awayCost (a b : ℝ) :=
  decay (995/1000*b)*(2*decay (995/1000*a)-1+allowance a)+allowance (a+b)

theorem away_bound (H : Normalized n f) (G : Good n)
    (hu : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hxy : x < y) (hy : y ≤ 1) (ha : 0 < a) (hb : 0 ≤ b)
    (ha' : a ≤ harmonicSum n*x) (hb' : b ≤ harmonicSum n*(y-x)) :
    |f y-f x| ≤ 1 + awayCost a b := by
  have h0 : 0 < x := by nlinarith
  have hn' : 104 ≤ (n:ℝ) := by exact_mod_cast G.hn
  have h₁ := priced_scale H G h0 hx.2 ha.le ha'
  have h₂ := priced_scale H G (h0.trans hxy) hy (by positivity : 0 ≤ a+b) (by linarith)
  have he := decay_mem (by positivity : 0 ≤ 995/1000*b)
  have hp := phi_price G hx ha.le ha'
  have hq := (phi_submul n hx.1 hxy.le hy).trans (mul_le_mul_of_nonneg_right
    (phi_price G (x := y-x) ⟨sub_nonneg.mpr hxy.le,by linarith⟩ hb hb') (phi_range n hx).1)
  have hf := paired_bound he hq (hu 0 ⟨le_rfl,by positivity⟩) (hu x ⟨hx.1,by linarith⟩) h₁ h₂
  unfold awayCost
  linarith only [hf,mul_le_mul_of_nonneg_left hp he.1]

end Mid
end Whitney.Maximum
