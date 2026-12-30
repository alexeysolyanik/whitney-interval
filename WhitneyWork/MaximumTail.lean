import WhitneyLean
import WhitneyWork.MaximumMoving
import WhitneyWork.SendovDecay

/-! The maximum for every order with harmonic sum at least sixty. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

open Real Filter

variable {n : ℕ} {f : ℝ → ℝ} {x y t : ℝ}

theorem phi_decreases (n : ℕ) (hxy : x ≤ y) (hy : y ≤ 1) : phi n y ≤ phi n x := by
  refine Finset.prod_le_prod₀ (fun i hi => unit_factor_nonneg hy
    (mem_indices.mp (Finset.mem_of_mem_erase hi)).1) ?_
  exact fun i _ => sub_le_sub_left (div_le_div_of_nonneg_right hxy (Nat.cast_nonneg i)) _

theorem phi_small (hh : 60 ≤ harmonicSum n) (hx : x ∈ Icc (0:ℝ) 1)
    (ha : 11/20 ≤ harmonicSum n*x) : phi n x ≤ 585/1000 := by
  have hn := order250 hh
  have hm : 0 < middle n := by unfold middle; omega
  have he := erase_sum_lower (indices n) (middle n)
  rw [harmonic_indices] at he
  have hs : (59/60)*harmonicSum n ≤ ∑ j ∈ (indices n).erase (middle n), recip j := by
    linarith only [hh,he,recip_le hm]
  refine (grid_exponential (s := (indices n).erase (middle n))
    (fun _ hi => (mem_indices.mp (Finset.mem_of_mem_erase hi)).1) hx.2).trans ?_
  refine le_trans (Real.exp_le_exp.mpr
    (show -(∑ j ∈ (indices n).erase (middle n), recip j)*x ≤ -(54/100) by
      linarith only [mul_le_mul_of_nonneg_right hs hx.1,ha])) ?_
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  have he' := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 54/100) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at he'
  linarith

theorem far (H : Normalized n f) (hh : 60 ≤ harmonicSum n)
    (hu : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ≤ 1)
    (hxy : x < y) (ha : 11/20 ≤ harmonicSum n*x) : |f y-f x| ≤ 12841/10000 := by
  have h0 : 0 < x := by nlinarith
  have h₁ := scale_estimate H hh h0 hx.2
  have h₂ := scale_estimate H hh (h0.trans hxy) hy
  have h₃ : |(phi n x - phi n y) * f 0| ≤ phi n x - phi n y := by
    have hp := sub_nonneg.mpr (phi_decreases n hxy.le hy)
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_of_le_one_right hp (hu _ ⟨le_rfl,by positivity⟩)
  have he : f y-f x = (f y-phi n y*f 0)-(f x-phi n x*f 0)-(phi n x-phi n y)*f 0 := by ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  linarith only [h₁,h₂,h₃,phi_small hh hx ha]

theorem oscillation_ordered (H : Normalized n f) (hh : 60 ≤ harmonicSum n)
    (hu : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ≤ 1)
    (hxy : x ≤ y) : |f y-f x| ≤ 12841/10000 := by
  rcases hxy.eq_or_lt with rfl|hlt
  · norm_num
  rcases le_total (harmonicSum n*x) (11/20) with ha|ha
  · exact near H hh hu hx hy hlt ha
  · exact far H hh hu hx hy hlt ha

theorem firstCell_large (hh : 60 ≤ harmonicSum n) : FirstCell n := by
  have hn := order250 hh
  intro f H hu x hx y hy
  rw [radius, ite_eq_right (by omega : ¬ n < 25)]
  apply (le_abs_self _).trans
  rcases le_total x y with h|h
  · rw [abs_sub_comm]
    linarith only [oscillation_ordered H hh hu hx hy.2 h]
  · linarith only [oscillation_ordered H hh hu hy hx.2 h]

theorem large_upper (hh : 60 ≤ harmonicSum n) :
    W n ≤ ENNReal.ofReal (642124/1000000) :=
  upper_of_firstCell (by have := order250 hh;omega) (firstCell_large hh)

theorem large_strict (hh : 60 ≤ harmonicSum n) : W n < W 3 :=
  compare (large_upper hh)

theorem eventually_strict : ∀ᶠ n : ℕ in atTop, W n < W 3 := by
  filter_upwards [Whitney.Sendov.shift_tendsto.eventually (eventually_ge_atTop (30:ℝ))] with n hn
  change 30 ≤ (harmonicSum n-1)/2 at hn
  exact large_strict (by linarith)

theorem remaining_orders
    (h : ∀ k : ℕ, 9 ≤ k → harmonicSum k < 60 → FirstCell k) (hn : 0 < n) :
    W n ≤ W 3 ∧ (n ≠ 3 → W n < W 3) := by
  apply max_of_firstCell _ hn
  intro k hk
  rcases lt_or_ge (harmonicSum k) 60 with he|he
  · exact h k hk he
  · exact firstCell_large he

end Whitney.Maximum
