import WhitneyLean
import WhitneyWork.MaximumTransport
import WhitneyWork.MaximumAway

/-! Scale estimate with H ≥ 6.1 and weighted interpolation on the first cell. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

open Real
namespace Shift
variable {n j : ℕ} {f : ℝ → ℝ} {a b s z u x y t : ℝ}

def loss (u : ℝ) : ℝ := 39/100 + max (1-u) 0 * decay u

theorem loss_nonneg (hu : 0 ≤ u) : 0 ≤ loss u := by
  exact add_nonneg (by norm_num) (mul_nonneg (le_max_right _ _) (decay_mem hu).1)

theorem loss_bound (hu : 0 ≤ u) (hv : u ≤ z ∨ 1 ≤ z) :
    (1-z)*exp (-z) ≤ max (1-u) 0 * decay u := by
  rcases le_or_gt 1 z with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le).trans
      (mul_nonneg (le_max_right _ _) (decay_mem hu).1)
  have he : u ≤ z := hv.resolve_right (not_le.mpr h)
  have ha := (Real.exp_le_exp.mpr (neg_le_neg he)).trans (exp_bound hu)
  have hb : 1-z ≤ max (1-u) 0 := (by linarith : 1-z ≤ 1-u).trans (le_max_left _ _)
  exact mul_le_mul hb ha (exp_pos _).le (le_max_right _ _)

theorem variable_area (hn : 250 ≤ n) (hj : j ∈ indices n)
    (ht : 0 < t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 834/1000*harmonicSum n*t) :
    (∫ v in t..1, |pointKernel n j v|) ≤ loss u / (509/100) - kernel n j 1 := by
  let s := ∑ i ∈ ((indices n).erase j).erase (middle n), recip i
  have hs : harmonicSum n - 1 - 1/125 ≤ s := by
    have h := erase_sum_lower (indices n) j
    rw [harmonic_indices] at h
    unfold s
    linarith only [h,erase_sum_lower ((indices n).erase j) (middle n),
      middle_large hn,recip_le (mem_indices.mp hj).1]
  have hh := (harmonic_large hn).1
  have hs' : 509/100 ≤ s := by linarith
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
  have he := loss_bound hu hv
  rw [neg_mul] at hb
  have ha : 0 ≤ ∫ v in z..t, |pointKernel n j v| :=
    intervalIntegral.integral_nonneg hz' fun _ _ => abs_nonneg _
  have hi := (pointKernel_cont n j).abs.intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi z t) (hi t 1)] at hb
  have h0 : 0 ≤ (∫ v in t..1, |pointKernel n j v|) + kernel n j 1 :=
    add_nonneg (intervalIntegral.integral_nonneg ht' fun _ _ => abs_nonneg _)
      (kernel_nonneg _ _ le_rfl)
  rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0:ℝ) < 509/100)]
  unfold loss
  linarith only [hb,he,mul_nonneg hp.le ha,mul_le_mul_of_nonneg_right hs' h0]

def allowance (a : ℝ) : ℝ := 202/1000 * loss (834/1000*a)

theorem priced_term (H : Normalized n f) (hn : 250 ≤ n)
    (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ harmonicSum n*t) (hj : j ∈ indices n) :
    |slope n j * ∫ v in t..1, pointKernel n j v * row n f (t/v) j| ≤
      weight n j * (loss (834/1000*a) / (509/100) - kernel n j 1) := by
  have hj' := (mem_indices.mp hj).2
  have he := compare_integrals ht' (pointKernel_cont n j) (pointKernel_cont n j).abs
    (H.row_cont ht hj') (fun _ _ => le_rfl) (fun _ hv => H.row_alpha ht hv hj')
  have hu := variable_area hn hj ht ht' (by positivity : 0 ≤ 834/1000*a)
    (by linarith only [ha'])
  rw [abs_mul, weight, mul_assoc, mul_left_comm (Kryakin.alpha n j)]
  exact mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left hu (alpha_bounds n j).1)) (abs_nonneg _)

theorem priced_scale (H : Normalized n f) (hn : 250 ≤ n)
    (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ harmonicSum n*t) :
    |f t - phi n t * f 0| ≤ phi n t + allowance a := by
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
  have hs : |Z| ≤ (∑ j ∈ indices n, weight n j) * (loss (834/1000*a) / (509/100)) -
        ∑ j ∈ indices n, weight n j * kernel n j 1 := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [← mul_sub]
    exact priced_term H hn ht ht' ha ha' hj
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
  have hc := loss_nonneg (by positivity : 0 ≤ 834/1000*a)
  linarith only [hs,h₀,h₁,endpoint_sum h3,hc,mul_le_mul_of_nonneg_right (weight_large hn) hc]

theorem phi_price (hn : 250 ≤ n) (hx : x ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (ha' : a ≤ harmonicSum n*x) : phi n x ≤ decay (998/1000*a) := by
  have he := erase_sum_lower (indices n) (middle n)
  rw [harmonic_indices] at he
  have hh := (harmonic_large hn).1
  have hs : (998/1000)*harmonicSum n ≤ ∑ j ∈ (indices n).erase (middle n), recip j := by
    linarith only [hh,he,middle_large hn]
  refine (grid_exponential (s := (indices n).erase (middle n))
    (fun _ hi => (mem_indices.mp (Finset.mem_of_mem_erase hi)).1) hx.2).trans ?_
  exact (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hs hx.1,ha'] :
    -(∑ j ∈ (indices n).erase (middle n), recip j)*x ≤ -(998/1000*a))).trans (exp_bound (by positivity))

def awayCost (a b : ℝ) :=
  decay (998/1000*b)*(2*decay (998/1000*a)-1+allowance a)+allowance (a+b)

theorem away_bound (H : Normalized n f) (hn : 250 ≤ n)
    (hu : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hxy : x < y) (hy : y ≤ 1) (ha : 0 < a) (hb : 0 ≤ b)
    (ha' : a ≤ harmonicSum n*x) (hb' : b ≤ harmonicSum n*(y-x)) :
    |f y-f x| ≤ 1 + awayCost a b := by
  have h0 : 0 < x := by nlinarith
  have hn' : 250 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ := priced_scale H hn h0 hx.2 ha.le ha'
  have h₂ := priced_scale H hn (h0.trans hxy) hy (by positivity : 0 ≤ a+b) (by linarith)
  have he := decay_mem (by positivity : 0 ≤ 998/1000*b)
  have hp := phi_price hn hx ha.le ha'
  have hq := (phi_submul n hx.1 hxy.le hy).trans (mul_le_mul_of_nonneg_right
    (phi_price hn (x := y-x) ⟨sub_nonneg.mpr hxy.le,by linarith⟩ hb hb') (phi_range n hx).1)
  have hf := paired_bound he hq (hu 0 ⟨le_rfl,by positivity⟩) (hu x ⟨hx.1,by linarith⟩) h₁ h₂
  unfold awayCost
  linarith only [hf,mul_le_mul_of_nonneg_left hp he.1]

end Shift
end Whitney.Maximum
