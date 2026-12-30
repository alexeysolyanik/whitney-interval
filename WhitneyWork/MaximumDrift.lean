import WhitneyLean
import WhitneyWork.MaximumScale

/-! A translated grid. Subtract φ(t) times the derivative at 0 before
estimating the coefficients, so the two large harmonic terms cancel. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

open Real

variable {n i j : ℕ} {f : ℝ → ℝ} {x y t : ℝ}

theorem double_drop (hh : 60 ≤ harmonicSum n) (hi : 0 < i) (hj : 0 < j)
    (ht : t ∈ Icc (0:ℝ) 1) :
    harmonicSum n * |t*gridProduct (((indices n).erase i).erase j) t| ≤ 39/100 := by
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
  rw [abs_of_nonneg (mul_nonneg ht.1 hk)]
  have hc : harmonicSum n ≤ 26/25*r := by linarith
  calc
    _ ≤ (26/25*r)*(t*exp (-r*t)) := mul_le_mul hc
      (mul_le_mul_of_nonneg_left (grid_exponential hs ht.2) ht.1)
      (mul_nonneg ht.1 hk) (by linarith)
    _ ≤ _ := by linarith only [he,exp_neg_one_upper]

theorem omitted_cost (hh : 60 ≤ harmonicSum n) (hi : i ∈ indices n)
    (ht : t ∈ Icc (0:ℝ) 1) :
    harmonicSum n * |omitted n i t - phi n t| ≤ 39/100 := by
  have hm : 0 < middle n := by have := order250 hh; unfold middle; omega
  have hl : |Kryakin.slope n i| ≤ 1 := by
    unfold Kryakin.slope
    have h₀ (j : ℕ) : 0 ≤ recip j := by unfold recip; positivity
    exact abs_le.mpr ⟨by linarith [recip_le hm,h₀ i],
      by linarith [recip_le (mem_indices.mp hi).1,h₀ (middle n)]⟩
  rw [omitted_split hi,add_sub_cancel_left,mul_assoc,abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) hl) (by linarith : 0 ≤ harmonicSum n)) ?_
  exact double_drop hh (mem_indices.mp hi).1 hm ht

theorem omitted_deriv_cost (hh : 60 ≤ harmonicSum n) (hi : i ∈ indices n)
    (ht : t ∈ Icc (0:ℝ) 1) : |t*deriv (omitted n i) t| ≤ 39/100 := by
  let s := (indices n).erase i
  have hh0 : 0 < harmonicSum n := by linarith
  apply le_of_mul_le_mul_left _ hh0
  change harmonicSum n * |t*deriv (gridProduct s) t| ≤ _
  rw [(grid_deriv _ _).deriv,mul_neg,abs_neg,Finset.mul_sum]
  have hs : ∑ j ∈ s, recip j ≤ harmonicSum n := by
    rw [← harmonic_indices]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => by unfold recip; positivity)
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh0.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 39/100))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have h0 : 0 ≤ recip j := by unfold recip; positivity
  rw [mul_left_comm t,abs_mul,abs_of_nonneg h0,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (double_drop hh (mem_indices.mp hi).1
    (mem_indices.mp (Finset.mem_of_mem_erase hj)).1 ht) h0

theorem anchor_cost (hh : 60 ≤ harmonicSum n) (ht : t ∈ Icc (0:ℝ) 1) :
    |deriv (fullProduct n) t + harmonicSum n * phi n t| ≤ 2/5 := by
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
  exact mul_le_mul_of_nonneg_left ((omitted_cost hh hi ht).trans (by norm_num)) h0

def drift (n i : ℕ) (t : ℝ) :=
  omitted n i t + t*deriv (omitted n i) t - phi n t

theorem drift_cost (hh : 60 ≤ harmonicSum n) (hi : i ∈ indices n)
    (ht : t ∈ Icc (0:ℝ) 1) : |drift n i t| ≤ 2/5 := by
  have he := omitted_cost hh hi ht
  have hd := omitted_deriv_cost hh hi ht
  have hv : |omitted n i t - phi n t| ≤ 1/100 := by
    nlinarith only [he,mul_le_mul_of_nonneg_right hh (abs_nonneg (omitted n i t-phi n t))]
  unfold drift
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans (by linarith)

end Whitney.Maximum
