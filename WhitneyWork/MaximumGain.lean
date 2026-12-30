import WhitneyLean
import WhitneyWork.MaximumInitial
import WhitneyWork.MaximumProducts

/-! A lower bound for the portion removed from the scale-integral remainder. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Mid
open Real

variable {n j : ℕ} {v z t : ℝ}

def low (x : ℝ) : ℝ := 1-x+46/100*x^2-x^3/6
def gain (x : ℝ) : ℝ := 2*x-3/2*x^2+46/75*x^3-5/24*x^4

theorem exp_low (hz : z ∈ Icc (0:ℝ) 1) :
    1-z+z^2/2-z^3/6 ≤ exp (-z) := by
  have he := (abs_le.mp (Real.exp_bound (x := -z)
    (by rw [abs_neg,abs_of_nonneg hz.1];exact hz.2) (by decide : 0 < 5))).1
  rw [abs_neg,abs_of_nonneg hz.1] at he
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [he,pow_nonneg hz.1 4,mul_le_mul_of_nonneg_right hz.2 (pow_nonneg hz.1 4)]

theorem full_low (hv : v ∈ Icc (0:ℝ) 1) (hh : 522/100 ≤ harmonicSum n) :
    exp (-harmonicSum n*v) - 5/6*v^2 ≤ fullProduct n v := by
  let H := harmonicSum n
  let g := fun u => exp (-H*u) - 5/6*u^2 - fullProduct n u
  let g' := fun u => (-H)*exp (-H*u) - (5/3)*u - deriv (fullProduct n) u
  have hd (u : ℝ) : HasDerivAt g (g' u) u := by
    have he := (((hasDerivAt_id' u).const_mul (-H)).exp.fun_sub
      (((hasDerivAt_id' u).fun_pow 2).const_mul (5/6:ℝ))).fun_sub
      (((full_smooth n).differentiable one_ne_zero u).hasDerivAt)
    unfold g g'
    convert he using 1
    ring
  have ha : AntitoneOn g (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).hasDerivWithinAt)
    intro u hu
    have h := interior_subset hu
    have he := grid_exponential (s := indices n) (fun _ hi => (mem_indices.mp hi).1) h.2
    have hl := grid_defect_le (Finset.Subset.refl (indices n)) h
    rw [harmonic_indices] at he hl
    have hp : exp (-(harmonicSum n-1)*u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) h.1)
    have hw := mul_le_of_le_one_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 5/3) h.1) hp
    change fullProduct n u ≤ _ at he
    change -deriv (fullProduct n) u - harmonicSum n*fullProduct n u ≤ _ at hl
    unfold g' H
    linarith only [hl,hw,mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ harmonicSum n)]
  have he := ha (left_mem_Icc.mpr zero_le_one) hv hv.1
  have h0 : g 0 = 0 := by simp [g,fullProduct]
  rw [h0] at he
  exact sub_nonpos.mp he

theorem kernel_low (G : Good n) (j : ℕ) (hv : v ∈ Icc (0:ℝ) 1)
    (ht : harmonicSum n*v ≤ 1) :
    low (harmonicSum n*v) ≤ kernel n j v := by
  have hp := G.lo
  have hu := exp_low (z := harmonicSum n*v) ⟨mul_nonneg (by linarith) hv.1,ht⟩
  have he := full_low hv G.lo
  have ha : 5/6*v^2 ≤ 4/100*(harmonicSum n*v)^2 := by
    have hb : (522/100:ℝ)^2 ≤ harmonicSum n ^ 2 := pow_le_pow_left₀ (by norm_num) hp 2
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg v),sq_nonneg v]
  have hl : fullProduct n v ≤ kernel n j v :=
    Shift.grid_base ((Finset.erase_subset (middle n) ((indices n).erase j)).trans (Finset.erase_subset j (indices n))) hv
  unfold low
  rw [← neg_mul] at hu
  linarith

theorem gain_range (hz : z ∈ Icc (0:ℝ) 1) : gain z ∈ Icc (0:ℝ) 1 := by
  let d := fun u : ℝ => 2-3*u+46/25*u^2-5/6*u^3
  have hd (x : ℝ) : HasDerivAt gain (d x) x := by
    have h := hasDerivAt_id' x
    convert (((h.const_mul 2).fun_sub ((h.fun_pow 2).const_mul (3/2:ℝ))).fun_add
      ((h.fun_pow 3).const_mul (46/75:ℝ))).fun_sub ((h.fun_pow 4).const_mul (5/24:ℝ)) using 1
    · rfl
    · unfold d;ring
  have hm : MonotoneOn gain (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    have h := interior_subset hx
    unfold d
    nlinarith only [h.2,sq_nonneg x,sq_nonneg (1-x),mul_le_mul_of_nonneg_right h.2 (sq_nonneg x)]
  constructor
  · exact (show 0 ≤ gain 0 by norm_num [gain]).trans (hm ⟨le_rfl,zero_le_one⟩ hz hz.1)
  · exact (hm hz ⟨zero_le_one,le_rfl⟩ hz.2).trans (by norm_num [gain])


theorem low_integral (H : ℝ) (u : ℝ) :
    H*(∫ v in (0:ℝ)..u, low (H*v)) =
      H*u-(H*u)^2/2 + 46/300*(H*u)^3 - (H*u)^4/24 := by
  let F := fun v => H*v-(H*v)^2/2 + 46/300*(H*v)^3 - (H*v)^4/24
  have hd (v : ℝ) : HasDerivAt F (H*low (H*v)) v := by
    have h := (hasDerivAt_id' v).const_mul H
    convert ((h.fun_sub ((h.fun_pow 2).div_const 2)).fun_add
      ((h.fun_pow 3).const_mul (46/300:ℝ))).fun_sub ((h.fun_pow 4).div_const 24) using 1
    unfold low;ring
  have hc : Continuous (fun x => low (H*x)) := by unfold low;fun_prop
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      ((hc.intervalIntegrable _ _).const_mul H)]
  unfold F
  ring

theorem saved (G : Good n) (j : ℕ) (hz : z ∈ Icc (0:ℝ) 1) (ht : t ≤ 1)
    (ht' : z ≤ harmonicSum n*t) :
    (∫ v in t..1, |pointKernel n j v|) ≤
      (∫ v in (0:ℝ)..1, |pointKernel n j v|) - gain z / harmonicSum n := by
  let H := harmonicSum n
  let u := z/H
  have hp : 0 < H := by unfold H;linarith [G.lo]
  have hu : 0 ≤ u := div_nonneg hz.1 hp.le
  have hu' : u ≤ t := (div_le_iff₀ hp).mpr (by unfold H;linarith)
  have he : H*u = z := mul_div_cancel₀ _ hp.ne'
  have hv : u ∈ Icc (0:ℝ) 1 := ⟨hu,hu'.trans ht⟩
  have hm := kernel_low G j hv (he.le.trans hz.2)
  have hc : Continuous (fun x => low (H*x)) := by unfold low;fun_prop
  have h₀ : (∫ v in (0:ℝ)..u, low (H*v)) ≤ (∫ v in (0:ℝ)..u, kernel n j v) := by
    refine intervalIntegral.integral_mono_on hu (hc.intervalIntegrable _ _)
      ((kernel_smooth n j).continuous.intervalIntegrable _ _) ?_
    intro v h
    exact kernel_low G j ⟨h.1,h.2.trans hv.2⟩
      ((mul_le_mul_of_nonneg_left h.2 hp.le).trans (he.le.trans hz.2))
  have hi := (pointKernel_cont n j).intervalIntegrable (μ := volume)
  have hk := (kernel_smooth n j).continuous.intervalIntegrable (μ := volume)
  have hx := tail_point_integral n j u
  have h₁ := point_integral n j
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hk 0 u) (hk u 1)] at h₁
  have h₂ : (∫ v in (0:ℝ)..u, pointKernel n j v) ≤
      ∫ v in (0:ℝ)..u, |pointKernel n j v| :=
    intervalIntegral.integral_mono_on hu (hi 0 u) (hi 0 u).abs (fun _ _ => le_abs_self _)
  have hr : gain z / H ≤ ∫ v in (0:ℝ)..u, |pointKernel n j v| := by
    rw [div_le_iff₀ hp,← he]
    have h₃ : u * low (H*u) + (∫ v in (0:ℝ)..u, low (H*v)) ≤
        ∫ v in (0:ℝ)..u, |pointKernel n j v| := by
      change low (H*u) ≤ _ at hm
      linarith only [mul_le_mul_of_nonneg_left hm hu,h₀,h₁,h₂,hx]
    have hy := mul_le_mul_of_nonneg_left h₃ hp.le
    rw [mul_add,low_integral] at hy
    unfold gain low at *
    linarith only [hy]
  have h₄ : 0 ≤ ∫ v in u..t, |pointKernel n j v| :=
    intervalIntegral.integral_nonneg hu' fun _ _ => abs_nonneg _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 u).abs (hi u 1).abs,
    ← intervalIntegral.integral_add_adjacent_intervals (hi u t).abs (hi t 1).abs]
  change _ ≤ _ - gain z/H
  linarith only [hr,h₄]

end Mid
end Whitney.Maximum
