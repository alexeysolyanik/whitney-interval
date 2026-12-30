import WhitneyLean
import WhitneyWork.MaximumDrift

/-! Estimate of the moving interpolant before applying the scale identity. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum


variable {n : ℕ} {f : ℝ → ℝ} {x y t : ℝ}

theorem derivative_gap (n : ℕ) (p : ℕ → ℝ) (t : ℝ) :
    (derivative (interpolant n p)).eval t - phi n t * (derivative (interpolant n p)).eval 0 =
      (deriv (fullProduct n) t + harmonicSum n * phi n t)*p 0 -
      ∑ i ∈ indices n, p i / (i:ℝ) * drift n i t := by
  have ha := ((full_smooth n).differentiable one_ne_zero t).hasDerivAt
  have hb : HasDerivAt (fun v => ∑ i ∈ indices n, p i / (i:ℝ) * (v * omitted n i v))
      (∑ i ∈ indices n, p i/(i:ℝ) * (omitted n i t + t*deriv (omitted n i) t)) t := by
    refine HasDerivAt.fun_sum (A := fun i v => p i/(i:ℝ)*(v * omitted n i v)) ?_
    intro i _
    have hd := ((hasDerivAt_id' t).fun_mul
      (((omitted_smooth n i).differentiable one_ne_zero t).hasDerivAt)).const_mul (p i / (i:ℝ))
    simpa only [one_mul] using hd
  have he := (ha.mul_const (p 0)).fun_sub hb
  have hf := ((interpolant n p).hasDerivAt t).unique
    (he.congr_of_eventuallyEq (Filter.Eventually.of_forall (interpolant_formula n p)))
  rw [hf,interpolant_derivative]
  simp only [drift,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

theorem primitive_small (H : Normalized n f)
    (hu : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) (hx : x ∈ Icc (0:ℝ) n) :
    |prim f x| ≤ x := by
  have hi := (H.cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc
    (μ := volume) hx.1
  refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
  have he := intervalIntegral.integral_mono_on hx.1 hi.abs
    (g := fun _ => (1:ℝ)) intervalIntegrable_const
    (fun v hv => hu v ⟨hv.1,hv.2.trans hx.2⟩)
  simpa using he

theorem moving_error (H : Normalized n f) (hh : 60 ≤ harmonicSum n)
    (hu : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    let P := interpolant n (shiftedMass n f x (1-x/n))
    |(derivative P).eval t - phi n t * (derivative P).eval 0| ≤ 2/5*(harmonicSum n*x) := by
  let p := shiftedMass n f x (1-x/n)
  have hn := order250 hh
  have hn' : 250 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : |p 0| ≤ x := by
    simpa [p,shiftedMass,coeff] using primitive_small H hu
      (x := x) ⟨hx.1,by linarith [hx.2]⟩
  have hs : ∑ i ∈ indices n, edge n f x i ≤ x*(harmonicSum n-1) := by
    rw [sum_indices];exact H.saving (by omega) hx.1 hx.2
  have hr : |∑ i ∈ indices n, p i / (i:ℝ) * drift n i t| ≤ x*(harmonicSum n-1)*(2/5) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2/5)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [abs_mul, ← shifted_edge]
    exact mul_le_mul_of_nonneg_left (drift_cost hh hi ht) (abs_nonneg _)
  dsimp only
  rw [derivative_gap]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have ha := mul_le_mul (anchor_cost hh ht) hp (abs_nonneg _) (by norm_num)
  change |deriv (fullProduct n) t + harmonicSum n * phi n t| * |p 0| +
    |∑ i ∈ indices n, p i / (i:ℝ) * drift n i t| ≤ _
  linarith only [ha,hr]

theorem phi_range (n : ℕ) (ht : t ∈ Icc (0:ℝ) 1) : phi n t ∈ Icc (0:ℝ) 1 := by
  refine ⟨omitted_nonneg _ _ ht.2,?_⟩
  exact Finset.prod_le_one₀ (fun i hi => unit_factor_nonneg ht.2
    (mem_indices.mp (Finset.mem_of_mem_erase hi)).1)
    (fun i _ => sub_le_self _ (div_nonneg ht.1 (Nat.cast_nonneg _)))

theorem near (H : Normalized n f) (hh : 60 ≤ harmonicSum n)
    (hu : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ≤ 1)
    (hxy : x < y) (ha : harmonicSum n*x ≤ 11/20) : |f y-f x| ≤ 12841/10000 := by
  have hn := order250 hh
  have hn' : (250:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hx' : x ≤ 1/2 := by nlinarith [hx.1]
  let h := 1-x/n
  let t := (y-x)/h
  let P := interpolant n (shiftedMass n f x h)
  obtain ⟨hh0,_,hg⟩ := shifted_grid (by omega : 15 ≤ n) hx.1 hx'
  have ht : 0 < t := div_pos (sub_pos.mpr hxy) hh0
  have hl : 99/100 ≤ h := by
    have e : x/n ≤ 1/100 := (div_le_iff₀ hn0).mpr (by linarith)
    unfold h;linarith
  have ht' : t ≤ 1 := by
    have e : x/n ≤ x := (div_le_iff₀ hn0).mpr (by nlinarith [hx.1])
    exact (div_le_one hh0).mpr (by linarith)
  have ht₀ := scale_estimate (H.translated_grid hh0 hg) hh ht ht'
  have he : x+h*t=y := by unfold t; rw [mul_div_cancel₀ _ (show h ≠ 0 from hh0.ne')]; ring
  change |f (x+h*t) - (derivative P).eval t / h -
    phi n t * (f (x+h*0) - (derivative P).eval 0 / h)| ≤ _ at ht₀
  rw [he,mul_zero,add_zero] at ht₀
  have ht₁ : |((derivative P).eval t - phi n t*(derivative P).eval 0)/h| ≤ 23/100 := by
    rw [abs_div,abs_of_pos (show 0 < h from hh0),div_le_iff₀ (show 0 < h from hh0)]
    exact (moving_error H hh hu hx ⟨ht.le,ht'⟩).trans (by linarith)
  have ht₂ : |(1-phi n t)*f x| ≤ 1-phi n t := by
    have hpos := sub_nonneg.mpr (phi_range n ⟨ht.le,ht'⟩).2
    rw [abs_mul,abs_of_nonneg hpos]
    exact mul_le_of_le_one_right hpos (hu x ⟨hx.1,by linarith⟩)
  have heq : f y-f x = (f y - (derivative P).eval t / h -
      phi n t * (f x - (derivative P).eval 0 / h)) +
      ((derivative P).eval t - phi n t*(derivative P).eval 0)/h - (1-phi n t)*f x := by ring
  rw [heq]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [ht₀,ht₁,ht₂]

end Whitney.Maximum
