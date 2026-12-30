import WhitneyLean
import WhitneyWork.MaximumProducts104

open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

open Shift
namespace Mid

variable {n i j : ℕ} {p q t : ℝ} {S : Finset ℕ}
theorem Zone.gap_small (Z : Zone n p q t) (hS : S ⊆ indices n) {c : ℝ}
    (hc : 1 ≤ c) (he : gridProduct S t - fullProduct n t ≤ t*c) :
    |gridProduct S q - phi n t * gridProduct S p| ≤ t*c := by
  have hp := Z.gap_lower hS
  have hb : 1/52+5/3*p ≤ c := by linarith [Z.hp.2]
  exact abs_le.mpr ⟨by linarith only [hp,mul_le_mul_of_nonneg_left hb Z.ht.1],
    Z.gap_upper hS (by linarith) he⟩

theorem Zone.full_cost (Z : Zone n p q t) :
    |deriv (fullProduct n) q - phi n t * deriv (fullProduct n) p| ≤ 5/3*t := by
  let w := fun i => recip i * (omitted n i q - phi n t * omitted n i p)
  have he : deriv (fullProduct n) q - phi n t * deriv (fullProduct n) p =
      -(∑ i ∈ indices n, w i) := by
    unfold w
    simp only [mul_sub,Finset.sum_sub_distrib,mul_left_comm (recip _) (phi n t),
      ← Finset.mul_sum,← full_deriv]
    ring
  rw [he,abs_neg]
  refine abs_le.mpr ⟨?_,?_⟩
  · have hl : ∑ i ∈ indices n, w i ≥
        ∑ i ∈ indices n, recip i * (-(t*(1/52+5/3*p))) := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_
        (by unfold recip; positivity)
      change -(t*(1/52+5/3*p)) ≤ gridProduct ((indices n).erase i) q -
        phi n t * gridProduct ((indices n).erase i) p
      linarith only [Z.gap_lower (Finset.erase_subset i (indices n))]
    rw [← Finset.sum_mul,harmonic_indices] at hl
    have hu : harmonicSum n*(1/52+5/3*p) ≤ 5/3 := by linarith only [Z.hi,Z.ha]
    linarith only [hl,mul_le_mul_of_nonneg_left hu Z.ht.1]
  · have hu : ∑ i ∈ indices n, w i ≤ ∑ i ∈ indices n, (recip i)^2*t := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h := Z.gap_upper (Finset.erase_subset i (indices n)) (by unfold recip; positivity :
        0 ≤ recip i) (grid_delete (Finset.Subset.refl _) Z.ht (mem_indices.mp hi).1)
      change recip i * (gridProduct ((indices n).erase i) q -
        phi n t * gridProduct ((indices n).erase i) p) ≤ _
      linarith only [mul_le_mul_of_nonneg_left h (by unfold recip; positivity : 0 ≤ recip i)]
    rw [← Finset.sum_mul] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (sq_grid_bound n) Z.ht.1)

theorem Zone.prime_cost (Z : Zone n p q t) (hi : i ∈ indices n) :
    |deriv (omitted n i) q - phi n t * deriv (omitted n i) p| ≤ harmonicSum n*(t*2) := by
  let S := (indices n).erase i
  have he (v : ℝ) : deriv (omitted n i) v =
      -(∑ j ∈ S, recip j * gridProduct (S.erase j) v) := (grid_deriv S v).deriv
  rw [he,he,mul_neg,neg_sub_neg,abs_sub_comm,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (sum_sub (Finset.erase_subset i (indices n)))
      (mul_nonneg Z.ht.1 (by norm_num : (0:ℝ) ≤ 2))))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have h0 : 0 ≤ recip j := by unfold recip; positivity
  have hj' := (mem_indices.mp (Finset.mem_of_mem_erase hj)).1
  have hi' := (mem_indices.mp hi).1
  rw [mul_left_comm (phi n t),← mul_sub,abs_mul,abs_of_nonneg h0]
  refine mul_le_mul_of_nonneg_left (Z.gap_small
    ((Finset.erase_subset j S).trans (Finset.erase_subset _ _)) (by norm_num) ?_) h0
  change gridProduct (S.erase j) t - gridProduct (indices n) t ≤ _
  linarith only [grid_delete (Finset.erase_subset i (indices n)) Z.ht hj',
    grid_delete (Finset.Subset.refl (indices n)) Z.ht hi',
    mul_le_mul_of_nonneg_left (recip_le hi') Z.ht.1,
    mul_le_mul_of_nonneg_left (recip_le hj') Z.ht.1]

theorem Zone.tangent_price (Z : Zone n p q t) (hi : i ∈ indices n) :
    |tangentAt n i q - phi n t * tangentAt n i p| ≤ (harmonicSum n+5/3)*t := by
  have h₀ : phi n t * omitted n i p - omitted n i q ≤ t*(4/15) :=
    (Z.gap_lower (Finset.erase_subset i (indices n))).trans
      (mul_le_mul_of_nonneg_left (by linarith [Z.hp.2]) Z.ht.1)
  have h₃ : omitted n i q - phi n t * omitted n i p ≤ t*1 :=
    Z.gap_upper (Finset.erase_subset i (indices n)) zero_le_one
      ((grid_delete (Finset.Subset.refl _) Z.ht (mem_indices.mp hi).1).trans
        (mul_le_mul_of_nonneg_left (recip_le (mem_indices.mp hi).1) Z.ht.1))
  have hm : 1 ≤ harmonicSum n := by
    rw [← harmonic_indices]
    have h1 : 1 ∈ indices n := mem_indices.mpr ⟨zero_lt_one,by have := Z.hn;omega⟩
    simpa [recip] using Finset.single_le_sum (f := recip)
      (fun j (_ : j ∈ indices n) => by unfold recip;positivity) h1
  have hn : (q-p)*deriv (omitted n i) q ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr Z.link.1) ?_
    change deriv (gridProduct ((indices n).erase i)) q ≤ _
    rw [(grid_deriv _ _).deriv,neg_nonpos]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (by unfold recip;positivity) ?_
    exact (grid_unit ((Finset.erase_subset j _).trans (Finset.erase_subset i (indices n)))
      ⟨Z.hp.1.trans Z.link.1,Z.hq⟩).1
  have h₁ : |(q-p)*deriv (omitted n i) q| ≤ t*harmonicSum n := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr Z.link.1)]
    exact mul_le_mul (by linarith [Z.link.2]) (prime_size _ _ ⟨Z.hp.1.trans Z.link.1,Z.hq⟩)
      (abs_nonneg _) Z.ht.1
  have h₂ : |p*(deriv (omitted n i) q - phi n t*deriv (omitted n i) p)| ≤ 7/5*t := by
    rw [abs_mul,abs_of_nonneg Z.hp.1]
    linarith only [mul_le_mul_of_nonneg_left (Z.prime_cost hi) Z.hp.1,
      mul_le_mul_of_nonneg_right Z.ha Z.ht.1]
  have he : tangentAt n i q - phi n t * tangentAt n i p =
      (omitted n i q-phi n t*omitted n i p) + (q-p)*deriv (omitted n i) q +
      p*(deriv (omitted n i) q-phi n t*deriv (omitted n i) p) := by
    unfold tangentAt;ring
  rw [he]
  apply abs_le.mpr
  constructor
  · linarith only [h₀,(abs_le.mp h₁).1,(abs_le.mp h₂).1]
  · linarith only [h₃,hn,(abs_le.mp h₂).2,mul_le_mul_of_nonneg_right hm Z.ht.1,Z.ht.1]

end Mid
end Whitney.Maximum
