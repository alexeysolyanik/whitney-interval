import WhitneyLean
import WhitneyWork.IntervalBands
import WhitneyWork.MaximumTransport

/-! Signs of the derivatives of the basis functions on a moving grid.
Here the second argument may be as large as 1+p. -/
open Set Polynomial Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

open Shift
variable {n i : ℕ} {S : Finset ℕ} {p q : ℝ}

def productLoss (S : Finset ℕ) (p : ℝ) :=
  ∑ i ∈ S, recip i * gridProduct (S.erase i) p
def slopeAt (S : Finset ℕ) (p : ℝ) :=
  gridProduct S p - p * productLoss S p

theorem grid_lb (hS : S ⊆ indices n) (hp : p ∈ Icc (0:ℝ) 1) :
    1-p*harmonicSum n ≤ gridProduct S p := by
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (sum_sub hS) hp.1) 1) ?_
  induction S using Finset.induction_on with
  | empty => simp [gridProduct]
  | @insert i s hi ih =>
    have sub : s ⊆ indices n := (Finset.subset_insert i s).trans hS
    have hu := (grid_unit sub hp).2
    have hh := ih sub
    rw [Finset.sum_insert hi]
    unfold gridProduct
    rw [Finset.prod_insert hi]
    change _ ≤ (1-p/i) * gridProduct s p
    have he := mul_le_of_le_one_right (div_nonneg hp.1 (Nat.cast_nonneg (α := ℝ) i)) hu
    rw [recip,mul_add,mul_one_div]
    linarith only [hh,he]

theorem grid_cap (hS : S ⊆ indices n) (hq : 0 ≤ q)
    (hu : ∀ i ∈ S, q ≤ (i:ℝ)) : gridProduct S q ∈ Icc (0:ℝ) 1 := by
  have he (i) (hi : i ∈ S) : 0 ≤ 1 - q/(i:ℝ) :=
    sub_nonneg.mpr ((div_le_one (by exact_mod_cast (mem_indices.mp (hS hi)).1 :
      0 < (i:ℝ))).mpr (hu i hi))
  exact ⟨Finset.prod_nonneg he, Finset.prod_le_one₀ he
    (fun _ _ => sub_le_self _ (div_nonneg hq (Nat.cast_nonneg _)))⟩

theorem loss_cap (hS : S ⊆ indices n) (hq : 0 ≤ q)
    (hu : ∀ i ∈ S, q ≤ (i:ℝ)) : productLoss S q ≤ harmonicSum n := by
  refine le_trans ?_ (sum_sub hS)
  refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (by unfold recip; positivity) ?_
  exact (grid_cap ((Finset.erase_subset _ _).trans hS) hq
    (fun j hj => hu j (Finset.mem_of_mem_erase hj))).2

theorem root_free_drop (hS : S ⊆ indices n) (hpq : p ≤ q)
    (hu : ∀ i ∈ S, q ≤ (i:ℝ)) : gridProduct S q ≤ gridProduct S p :=
  by
  unfold gridProduct
  exact Finset.prod_le_prod₀ (fun i hi => sub_nonneg.mpr ((div_le_one (by
    exact_mod_cast (mem_indices.mp (hS hi)).1 : 0 < (i:ℝ))).mpr (hu i hi))) (fun i _ => sub_le_sub_left (div_le_div_of_nonneg_right hpq
    (Nat.cast_nonneg (α := ℝ) i)) 1)

theorem split_grid (hi : i ∈ S) (p : ℝ) :
    gridProduct S p = (1-p/(i:ℝ))*gridProduct (S.erase i) p :=
  (Finset.mul_prod_erase _ (fun j : ℕ => 1-p/j) hi).symm

theorem drop_aux (hS : S ⊆ indices n) (hp : 0 ≤ p) (hsmall : p ≤ 1/4)
    (hpq : p ≤ q) (hu : ∀ i ∈ S, q ≤ (i:ℝ)) (hi : i ∈ S) :
    gridProduct (S.erase i) p - gridProduct (S.erase i) q ≤
      2*(gridProduct S p - gridProduct S q) := by
  have sub := (Finset.erase_subset i S).trans hS
  have hu' := fun j (hj : j ∈ S.erase i) => hu j (Finset.mem_of_mem_erase hj)
  have he := root_free_drop sub hpq hu'
  have hdiv := div_le_self hp (show 1 ≤ (i:ℝ) by exact_mod_cast (mem_indices.mp (hS hi)).1)
  have hm := div_le_div_of_nonneg_right hpq (Nat.cast_nonneg (α := ℝ) i)
  have hk := (grid_cap sub (hp.trans hpq) hu').1
  rw [split_grid hi p,split_grid hi q]
  linarith only [mul_nonneg (show 0 ≤ 1-2*(p/i) by linarith) (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_right hm hk]

theorem root_free_slope (hS : S ⊆ indices n) (hp : 0 ≤ p) (hsmall : p ≤ 1/4)
    (hs : p*harmonicSum n ≤ 1/4)
    (hpq : p ≤ q) (hu : ∀ i ∈ S, q ≤ (i:ℝ)) : slopeAt S q ≤ slopeAt S p := by
  let δ := gridProduct S p-gridProduct S q
  have hd : 0 ≤ δ := sub_nonneg.mpr (root_free_drop hS hpq hu)
  have hm : 0 ≤ productLoss S q := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by unfold recip; positivity)
      (grid_cap ((Finset.erase_subset _ _).trans hS) (hp.trans hpq)
        (fun j hj => hu j (Finset.mem_of_mem_erase hj))).1
  have e : productLoss S p - productLoss S q ≤ harmonicSum n * (2*δ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_sub hS) (by positivity : 0 ≤ 2*δ))
    rw [productLoss,productLoss,← Finset.sum_sub_distrib,Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (drop_aux hS hp hsmall hpq hu hi) (by unfold recip; positivity)
  have h₁ := mul_le_mul_of_nonneg_left e hp
  have h₂ := mul_le_mul_of_nonneg_right hs hd
  unfold slopeAt
  unfold δ at h₁ h₂ hd
  linarith only [hd,h₁,h₂,mul_le_mul_of_nonneg_right hpq hm]

theorem split_loss (hi : 1 ∈ S) (q : ℝ) :
    productLoss S q = gridProduct (S.erase 1) q + (1-q)*productLoss (S.erase 1) q := by
  unfold productLoss
  rw [← Finset.add_sum_erase _ _ hi,show recip 1=1 by norm_num [recip],one_mul,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i h => ?_
  have h1 : 1 ∈ S.erase i := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1.symm,hi⟩
  rw [split_grid h1,Finset.erase_right_comm,Nat.cast_one,div_one];ring

theorem sign_pair (hS : S ⊆ indices n) (hp : 0 ≤ p) (hsmall : p ≤ 1/4)
    (hs : p*harmonicSum n ≤ 1/4)
    (hpq : p ≤ q) (hqu : q ≤ 1+p) :
    gridProduct S q ≤ gridProduct S p ∧ slopeAt S q ≤ slopeAt S p := by
  have he (i : ℕ) (hi : i ∈ S) (hne : i ≠ 1) : q ≤ (i:ℝ) := by
    have := (mem_indices.mp (hS hi)).1
    have hi' : (2:ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    linarith
  by_cases hu : ∀ i ∈ S, q ≤ (i:ℝ)
  · exact ⟨root_free_drop hS hpq hu,root_free_slope hS hp hsmall hs hpq hu⟩
  push Not at hu
  obtain ⟨i,hi,hu⟩ := hu
  have : i = 1 := by by_contra e; exact hu.not_ge (he i hi e)
  subst i
  norm_num at hu
  have hq := hp.trans hpq
  have hsub := (Finset.erase_subset (1:ℕ) S).trans hS
  have flag : ∀ j ∈ S.erase 1, q ≤ (j:ℝ) :=
    fun j hj => he j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
  have h₀ := (grid_cap hsub hq flag).1
  have h₁ := loss_cap hsub hq flag
  have h₂ := grid_lb hS (show p ∈ Icc (0:ℝ) 1 from ⟨hp,by linarith⟩)
  have h₃ := loss_cap hS hp (fun j hj => by
    have : (1:ℝ) ≤ j := by exact_mod_cast (mem_indices.mp (hS hj)).1
    linarith)
  have h₄ : 0 ≤ harmonicSum n := by rw [← harmonic_indices]; exact Finset.sum_nonneg (fun _ _ => by unfold recip; positivity)
  have h₅ : (q-1)*productLoss (S.erase 1) q ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ q-1)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : q-1 ≤ p) h₄).trans hs)
  unfold slopeAt
  rw [split_grid hi q,split_loss hi q,Nat.cast_one,div_one]
  constructor
  · linarith only [mul_nonpos_of_nonpos_of_nonneg (by linarith : 1-q ≤ 0) h₀,h₂,hs]
  · linarith only [h₂,hs,mul_le_mul_of_nonneg_left h₃ hp,
      mul_nonpos_of_nonpos_of_nonneg (by linarith : 1-2*q ≤ 0) h₀,
      mul_le_mul_of_nonneg_left h₅ hq, hqu,hsmall]

end Whitney.Maximum.Flow
