import WhitneyLean
import WhitneyWork.IntervalSlope

/-! A lower estimate for the increase of the slope. -/
open Set Polynomial Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

open Shift
variable {n i : ℕ} {S : Finset ℕ} {p q t : ℝ}

theorem harmonic_nine (hn : 9 ≤ n) : 5/2 ≤ harmonicSum n := by
  refine le_trans ?_ (harmonic_mono hn)
  norm_num [harmonicSum,Finset.sum_range_succ]

theorem sub_product (hS : S ⊆ indices n) (hp : p ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hq : q=p+h n p*t) :
    gridProduct S q ≤ gridProduct S p*gridProduct S t := by
  have hn : q ≤ 1+p := by
    rw [hq]
    have hr : h n p ≤ 1 := sub_le_self _ (div_nonneg hp.1 (Nat.cast_nonneg _))
    linarith [mul_le_mul_of_nonneg_right hr ht.1,ht.2]
  by_cases hu : ∀ i ∈ S, q ≤ (i:ℝ)
  · unfold gridProduct
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i hi => sub_nonneg.mpr ((div_le_one (by
      exact_mod_cast (mem_indices.mp (hS hi)).1 : 0 < (i:ℝ))).mpr (hu i hi))) ?_
    intro i hi
    have hij := mem_indices.mp (hS hi)
    have hip : 0 < (i:ℝ) := by exact_mod_cast hij.1
    have he := one_div_le_one_div_of_le hip (show (i:ℝ) ≤ n by exact_mod_cast hij.2)
    have hf := mul_le_mul_of_nonneg_left he hp.1
    rw [mul_one_div,mul_one_div] at hf
    rw [hq,h,add_div,mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_right hf (div_nonneg ht.1 hip.le)]
  · push Not at hu
    obtain ⟨i,hi,hu⟩ := hu
    have him := (mem_indices.mp (hS hi)).1
    have hq' : ∀ j ∈ S.erase i, q ≤ (j:ℝ) := by
      intro j hj
      have h := Finset.mem_erase.mp hj
      have := (mem_indices.mp (hS h.2)).1
      have : (i:ℝ) < 2 := by linarith [hp.2]
      have h2 : i < 2 := by exact_mod_cast this
      have : 2 ≤ j := by omega
      exact le_trans (by linarith [hp.2] : q ≤ 2) (by exact_mod_cast this)
    have ha := grid_cap ((Finset.erase_subset _ _).trans hS)
      (le_trans (Nat.cast_nonneg _) hu.le) hq'
    rw [split_grid hi q]
    have hh : 0 < (i:ℝ) := by exact_mod_cast him
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((one_le_div hh).mpr hu.le)) ha.1).trans
      (mul_nonneg (grid_unit hS hp).1 (grid_unit hS ht).1)

theorem drop_product (hS : S ⊆ indices n) (ht : t ∈ Icc (0:ℝ) 1) :
    (∑ i ∈ S, recip i)*t*gridProduct S t ≤ 1-gridProduct S t := by
  rcases ht.1.eq_or_lt with h|h
  · simp [←h,gridProduct]
  have hc : Continuous (gridProduct S) :=
    continuous_iff_continuousAt.mpr fun x => (grid_deriv S x).continuousAt
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (gridProduct S) (fun u => -productLoss S u)
    h hc.continuousOn (fun u _ => grid_deriv S u)
  have he := grid_decay (fun i hi => (mem_indices.mp (hS hi)).1) hz.1.le (hz.2.le.trans ht.2)
  rw [(grid_deriv S z).deriv,neg_neg] at he
  have hh := root_free_drop hS hz.2.le (fun i hi => ht.2.trans (by
    exact_mod_cast (mem_indices.mp (hS hi)).1))
  have hs : 0 ≤ ∑ i ∈ S, recip i := Finset.sum_nonneg fun _ _ => by unfold recip; positivity
  have hu := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hh hs).trans he) h.le
  rw [sub_zero,eq_div_iff h.ne',show gridProduct S 0=1 by simp [gridProduct]] at e
  unfold productLoss at e
  linarith only [hu,e]

theorem omitted_drop (hn : 9 ≤ n) (hi : i ∈ indices n) (ht : t ∈ Icc (0:ℝ) 1) :
    (harmonicSum n-1)*(1-phi n t) ≤ harmonicSum n*(1-omitted n i t) := by
  have hm := grid_base (Finset.erase_subset (middle n) (indices n)) ht
  change fullProduct n t ≤ phi n t at hm
  have he := drop_product (Finset.erase_subset i (indices n)) ht
  have hh := harmonic_nine hn
  have h₀ : 0 ≤ t*omitted n i t := mul_nonneg ht.1 (omitted_nonneg _ _ ht.2)
  have h₁ : recip i ≤ 1 := (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by exact_mod_cast (mem_indices.mp hi).1 : (1:ℝ) ≤ i)).trans (by norm_num)
  rw [Finset.sum_erase_eq_sub hi,harmonic_indices] at he
  change (harmonicSum n-recip i)*t*omitted n i t ≤ 1-omitted n i t at he
  have eu : fullProduct n t = omitted n i t - recip i*(t*omitted n i t) := by
    rw [full_omitted hi,recip];ring
  have hx := mul_le_mul_of_nonneg_left (sub_le_sub_left hm 1)
    (show 0 ≤ harmonicSum n-1 by linarith)
  rw [eu] at hx
  linarith only [hx,he,mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h₀ h₁)
    (show 0 ≤ harmonicSum n by linarith)]

theorem full_increase (hn : 9 ≤ n) (hp : p ∈ Icc (0:ℝ) 1) (hs : p*harmonicSum n ≤ 1/4)
    (ht : t ∈ Icc (0:ℝ) 1) (hq : q=p+h n p*t) :
    1-phi n t ≤ deriv (fullProduct n) q - deriv (fullProduct n) p := by
  have hh := harmonic_nine hn
  have hφ : 0 ≤ 1-phi n t :=
    sub_nonneg.mpr (grid_unit (Finset.erase_subset (middle n) (indices n)) ht).2
  have h₀ : 0 < harmonicSum n := by linarith
  apply le_of_mul_le_mul_left _ h₀
  rw [show deriv (fullProduct n) q - deriv (fullProduct n) p =
    -deriv (fullProduct n) p - -deriv (fullProduct n) q by ring,full_deriv,full_deriv,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  conv_lhs => lhs;rw [←harmonic_indices]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hsub := Finset.erase_subset i (indices n)
  have h1 : omitted n i q ≤ omitted n i p * omitted n i t := sub_product hsub hp ht hq
  have h2 : 1-p*harmonicSum n ≤ omitted n i p := grid_lb hsub hp
  have h3 : 0 ≤ 1-omitted n i t := sub_nonneg.mpr (grid_unit hsub ht).2
  have hp0 : 3/4 ≤ omitted n i p := by linarith only [hs,h2]
  have hu : 1-phi n t ≤ harmonicSum n*(omitted n i p-omitted n i q) := by
    have h4 : 3/4*(1-omitted n i t) ≤ omitted n i p-omitted n i q := by
      linarith only [h1,mul_le_mul_of_nonneg_right hp0 h3]
    linarith only [omitted_drop hn hi ht,mul_le_mul_of_nonneg_left h4 h₀.le,
      mul_le_mul_of_nonneg_right hh hφ,hφ]
  linarith only [mul_le_mul_of_nonneg_left hu (by unfold recip; positivity : 0 ≤ recip i)]

end Whitney.Maximum.Flow
