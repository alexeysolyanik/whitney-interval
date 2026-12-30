import WhitneyLean
import WhitneyWork.MaximumAway

/-! Quantify the change of grid with a bound on the separation. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

open Real

variable {n i j : ℕ} {f : ℝ → ℝ} {a b c d x y t : ℝ}

def Short (n : ℕ) (t c : ℝ) : Prop :=
  ∀ i j : ℕ, 0 < i → 0 < j →
    harmonicSum n * |t*gridProduct (((indices n).erase i).erase j) t| ≤ c

def envelope (b d : ℝ) := min (d*decay (777/1000*b)) ((3/8)/(777/1000))
theorem envelope_nonneg (hb : 0 ≤ b) (hd : 0 ≤ d) : 0 ≤ envelope b d :=
  le_min (mul_nonneg hd (decay_mem (by positivity : 0 ≤ 777/1000*b)).1) (by norm_num)

theorem short_grid (hh : 9 ≤ harmonicSum n) (ht : t ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b)
    (hu : b ≤ harmonicSum n*t)
    (hd : harmonicSum n*t ≤ (250/249)*d ∨ 1 ≤ d*decay (777/1000*b)) :
    Short n t (250/249*envelope b d) := by
  intro i j hi hj
  let s := ((indices n).erase i).erase j
  let r := ∑ k ∈ s, recip k
  have hr : harmonicSum n - 2 ≤ r := by
    rw [← harmonic_indices]
    exact omit_two _ hi hj
  have hs : ∀ k ∈ s, 0 < k := fun k hk =>
    (mem_indices.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))).1
  have hk : 0 ≤ gridProduct s t :=
    Finset.prod_nonneg (fun _ h => unit_factor_nonneg ht.2 (hs _ h))
  have he : r*t*exp (-r*t) ≤ exp (-1) := by
    have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r*t-1)) (exp_pos (-r*t)).le
    rw [sub_add_cancel,← exp_add,show r*t-1 + -r*t = -1 by ring] at hu
    exact hu
  have hm : 777/1000*harmonicSum n ≤ r := by linarith
  have hl := mul_le_mul_of_nonneg_right hm ht.1
  have h0 : 0 ≤ harmonicSum n := by linarith
  rw [abs_of_nonneg (mul_nonneg ht.1 hk),← mul_assoc]
  have hk' : gridProduct s t ≤ exp (-r*t) := grid_exponential hs ht.2
  have ht' := mul_le_mul_of_nonneg_left hk' (mul_nonneg h0 ht.1)
  have hc : harmonicSum n*t*gridProduct s t ≤ (250/249)*((3/8)/(777/1000)) := by
    linarith only [ht',mul_le_mul_of_nonneg_right hl (exp_pos (-r*t)).le,he,exp_neg_one_upper]
  unfold envelope
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 250/249)]
  refine le_min ?_ hc
  rcases hd with hd|hd
  · have hq : exp (-r*t) ≤ decay (777/1000*b) :=
      (Real.exp_le_exp.mpr (show -r*t ≤ -(777/1000*b) by linarith)).trans
        (exp_bound (by positivity))
    rw [← mul_assoc (250/249:ℝ)]
    exact mul_le_mul hd (hk'.trans hq) hk ((mul_nonneg h0 ht.1).trans hd)
  · linarith only [hc,hd]

variable (hh : 9 ≤ harmonicSum n) (hc : 0 ≤ c) (hs : Short n t c)
include hh hc hs
omit hc in
theorem diffCost (hi : i ∈ indices n)
    :
    harmonicSum n * |omitted n i t - phi n t| ≤ c := by
  have hm : 0 < middle n := by have := order_of_nine hh; unfold middle; omega
  have hl : |Kryakin.slope n i| ≤ 1 := by
    unfold Kryakin.slope
    have h₀ (j : ℕ) : 0 ≤ recip j := by unfold recip; positivity
    exact abs_le.mpr ⟨by linarith [recip_le hm,h₀ i],
      by linarith [recip_le (mem_indices.mp hi).1,h₀ (middle n)]⟩
  rw [omitted_split hi,add_sub_cancel_left,mul_assoc,abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) hl) (by linarith : 0 ≤ harmonicSum n)) ?_
  exact hs _ _ (mem_indices.mp hi).1 hm

theorem derivCost (hi : i ∈ indices n)
    : |t*deriv (omitted n i) t| ≤ c := by
  let s := (indices n).erase i
  have hh0 : 0 < harmonicSum n := by linarith
  apply le_of_mul_le_mul_left _ hh0
  change harmonicSum n * |t*deriv (gridProduct s) t| ≤ _
  rw [(grid_deriv _ _).deriv,mul_neg,abs_neg,Finset.mul_sum]
  have hsum : ∑ j ∈ s, recip j ≤ harmonicSum n := by
    rw [← harmonic_indices]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => by unfold recip; positivity)
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh0.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum hc)
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have h0 : 0 ≤ recip j := by unfold recip; positivity
  rw [mul_left_comm t,abs_mul,abs_of_nonneg h0,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hs _ _ (mem_indices.mp hi).1
    (mem_indices.mp (Finset.mem_of_mem_erase hj)).1) h0

theorem originDrift :
    |deriv (fullProduct n) t + harmonicSum n * phi n t| ≤ (10/9*c) := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < harmonicSum n)
  have he : deriv (fullProduct n) t + harmonicSum n * phi n t =
      -(∑ i ∈ indices n, recip i * (omitted n i t - phi n t)) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,harmonic_indices,
      ← full_deriv]
    ring
  rw [he,abs_neg]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (by linarith : 0 ≤ harmonicSum n)).trans ?_
  rw [Finset.mul_sum]
  conv_rhs => rw [← harmonic_indices, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h0 : 0 ≤ recip i := by unfold recip; positivity
  rw [abs_mul,abs_of_nonneg h0,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((diffCost hh hs hi).trans (by linarith)) h0

theorem derivDrift (hi : i ∈ indices n)
    : |drift n i t| ≤ (10/9*c) := by
  have he := diffCost hh hs hi
  have hd := derivCost hh hc hs hi
  have hv : |omitted n i t - phi n t| ≤ c/9 := by
    nlinarith only [he,mul_le_mul_of_nonneg_right hh (abs_nonneg (omitted n i t-phi n t))]
  unfold drift
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans (by linarith)

end Whitney.Maximum
