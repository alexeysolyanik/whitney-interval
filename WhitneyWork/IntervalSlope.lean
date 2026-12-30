import WhitneyLean
import WhitneyWork.IntervalSigns

/-! The weighted interpolant maximizes the difference of the two slopes. -/
open Set Polynomial Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

open Shift
variable {n : ℕ} {u p q t : ℝ}

def budget (n i : ℕ) := h n i * Kryakin.alpha n i
def slopePoly (n : ℕ) := fun x : ℝ => (interpolant n (budget n)).eval x

theorem slopePoly_diff (n : ℕ) : Differentiable ℝ (slopePoly n) :=
  fun x => ((interpolant n (budget n)).hasDerivAt x).differentiableAt

theorem slopePoly_eval (n : ℕ) (x : ℝ) :
    deriv (slopePoly n) x = (derivative (interpolant n (budget n))).eval x :=
  ((interpolant n (budget n)).hasDerivAt x).deriv

theorem slope_drop (hsmall : p ≤ 1/4) (hp : 0 ≤ p) (hs : p*harmonicSum n ≤ 1/4)
    (hpq : p ≤ q) (hqu : q ≤ 1+p) (i : ℕ) : tangentAt n i q ≤ tangentAt n i p := by
  have he := (sign_pair (Finset.erase_subset i (indices n)) hp hsmall hs hpq hqu).2
  change gridProduct ((indices n).erase i) q + q*deriv (gridProduct ((indices n).erase i)) q ≤
    gridProduct ((indices n).erase i) p + p*deriv (gridProduct ((indices n).erase i)) p
  rw [(grid_deriv _ _).deriv,(grid_deriv _ _).deriv,mul_neg,mul_neg,← sub_eq_add_neg,← sub_eq_add_neg]
  exact he

theorem slope_up (hsmall : p ≤ 1/4) (hp : 0 ≤ p) (hs : p*harmonicSum n ≤ 1/4)
    (hpq : p ≤ q) (hqu : q ≤ 1+p) : deriv (fullProduct n) p ≤ deriv (fullProduct n) q := by
  apply neg_le_neg_iff.mp
  rw [full_deriv,full_deriv]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by unfold recip; positivity)
  exact (sign_pair (Finset.erase_subset i (indices n)) hp hsmall hs hpq hqu).1

theorem slope_cost (hsmall : p ≤ 1/4) (hp : 0 ≤ p) (hs : p*harmonicSum n ≤ 1/4)
    (hpq : p ≤ q) (hqu : q ≤ 1+p) (b : ℕ → ℝ)
    (hb : ∀ i ≤ n, |b i| ≤ h n i * Kryakin.alpha n i) :
    |(derivative (interpolant n b)).eval q - (derivative (interpolant n b)).eval p| ≤
      deriv (slopePoly n) q - deriv (slopePoly n) p := by
  let R := deriv (fullProduct n) q - deriv (fullProduct n) p
  let D := fun i => tangentAt n i p - tangentAt n i q
  have eq (z : ℕ → ℝ) : (derivative (interpolant n z)).eval q -
      (derivative (interpolant n z)).eval p =
      R*z 0 + ∑ i ∈ indices n, z i / (i:ℝ) * D i := by
    rw [expanded,expanded]
    simp only [D,mul_sub,Finset.sum_sub_distrib,R]
    ring
  have er : 0 ≤ R := sub_nonneg.mpr (slope_up hsmall hp hs hpq hqu)
  rw [slopePoly_eval,slopePoly_eval,eq,eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg er]
    exact mul_le_mul_of_nonneg_left (hb _ (Nat.zero_le _)) er
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hd : 0 ≤ D i := sub_nonneg.mpr (slope_drop hsmall hp hs hpq hqu i)
    rw [abs_mul,abs_div,Nat.abs_cast,abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hb _ (mem_indices.mp hi).2) (Nat.cast_nonneg _)) hd

theorem slope_lemma (hn : 9 ≤ n) (hu : u ≤ 1/4) (he : u*harmonicSum n ≤ 1/4)
    (ht : t ∈ Icc (0:ℝ) 1) : slope_test n u t (slopePoly n) := by
  intro p hp b hb
  have hv := (safe hn (show p ∈ Icc (0:ℝ) (1/2) from ⟨hp.1,by linarith [hp.2]⟩))
  have hs : 0 ≤ harmonicSum n := by
    rw [← harmonic_indices]
    exact Finset.sum_nonneg fun _ _ => by unfold recip; positivity
  rw [show t+h n t*p=p+h n p*t by unfold h;ring]
  exact slope_cost (hp.2.trans hu) hp.1 ((mul_le_mul_of_nonneg_right hp.2 hs).trans he)
    (le_add_of_nonneg_right (mul_nonneg (by linarith [hv.1]) ht.1))
    (by linarith [mul_le_of_le_one_left ht.1 hv.2, ht.2]) b hb

end Whitney.Maximum.Flow
