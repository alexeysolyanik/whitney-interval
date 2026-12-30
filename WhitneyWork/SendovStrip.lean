import WhitneyLean
import WhitneyWork.SendovJoint
import WhitneyWork.SendovInterior

/-! The gap between x = 1/n and the first interpolation node.
Here y = (n-1)x, with x on the original unit interval. -/

open Finset Set
noncomputable section
namespace Whitney.Sendov

def boundFactor (s : Finset ℕ) (d : ℕ → ℝ) (y : ℝ) :=
  cardZero s d y * (1 + y * ∑ i ∈ s, d i)

variable {s t : Finset ℕ} {d : ℕ → ℝ} {y : ℝ}

theorem factor_subset (hst : t ⊆ s) (hd : ∀ i ∈ s, d i ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    boundFactor s d y ≤ boundFactor t d y := by
  suffices hh : ∀ u : Finset ℕ, (∀ i ∈ u ∪ t, d i ∈ Icc (0:ℝ) 1) →
      boundFactor (u ∪ t) d y ≤ boundFactor t d y by
    have eq := Finset.union_eq_left.mpr hst
    simpa only [eq] using hh s (by rw [eq]; exact hd)
  intro w
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i v _ ih =>
    rw [Finset.insert_union]
    intro hd
    let u := v ∪ t
    change boundFactor (insert i u) d y ≤ _
    by_cases hi : i ∈ u
    · rw [Finset.insert_eq_of_mem hi]
      exact ih fun j hj => hd j (mem_insert_of_mem hj)
    have hdu : ∀ j ∈ u, d j ∈ Icc (0:ℝ) 1 := fun j hj => hd j (mem_insert_of_mem hj)
    refine le_trans ?_ (ih hdu)
    have h0 := mul_nonneg hy.1 (hd i (mem_insert_self i u)).1
    have hu := mul_nonneg hy.1 (sum_nonneg (s := u) (f := d) fun j hj => (hdu j hj).1)
    have hr := (product_bounds hdu hy).1
    unfold boundFactor
    rw [show cardZero (insert i u) d y = (1-y*d i)*cardZero u d y by
      simp only [cardZero,prod_insert hi],sum_insert hi]
    have h : (1-y*d i)*(1+y*(d i + ∑ j ∈ u, d j)) ≤ 1+y*∑ j ∈ u, d j := by
      nlinarith only [mul_nonneg h0 (add_nonneg h0 hu)]
    nlinarith only [mul_le_mul_of_nonneg_left h hr]

theorem bound_234 (hy : y ∈ Icc (4/5:ℝ) 1) :
    boundFactor {2,3,4} reciprocal y ≤ 1232/1875 := by
  obtain ⟨hl,hu⟩ := hy
  norm_num [boundFactor,cardZero,reciprocal]
  have h : 0 ≤ (y-4/5)*(643/1500 + 643/1200*y-473/1440*y^2+13/288*y^3) := by
    apply mul_nonneg (by linarith)
    nlinarith [pow_nonneg (by linarith : 0 ≤ y) 3]
  nlinarith only [h]

theorem strip_five {N : ℕ} (hN : 4 ≤ N) (hy : y ∈ Icc (4/5:ℝ) 1) {b : ℕ → ℝ}
    (hb : ∀ i ∈ positiveNodes N, 0 ≤ b i)
    (hs : ∑ i ∈ positiveNodes N, b i ≤ ∑ i ∈ positiveNodes N, reciprocal i) :
    majorant (positiveNodes N) reciprocal b y ≤ 1232/1875 := by
  have h1 : 1 ∈ positiveNodes N := mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩
  have h0 : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1],hy.2⟩
  have hr : reciprocal 1 = 1 := by norm_num [reciprocal]
  have hd : ∀ i ∈ (positiveNodes N).erase 1, reciprocal i ∈ Icc (0:ℝ) 1 :=
    fun i hi => reciprocal_mem i (mem_of_mem_erase hi)
  have he : ({2,3,4}:Finset ℕ) ⊆ (positiveNodes N).erase 1 := by
    intro i hi
    simp [positiveNodes] at hi ⊢
    omega
  refine (first_estimate h1 hr reciprocal_mem hb h0).trans
    (le_trans ?_ ((factor_subset he hd h0).trans (bound_234 hy)))
  apply mul_le_mul_of_nonneg_left _ (product_bounds hd h0).1
  rw [← add_sum_erase _ reciprocal h1,hr] at hs
  nlinarith only [mul_le_mul_of_nonneg_left hs h0.1]

theorem strip_four (hy : y ∈ Icc (3/4:ℝ) 1) :
    envelope 3 (fun i => if i = 0 ∨ i = 3 then 1 else 5/6) y ≤ 37/64-1/24 := by
  obtain ⟨hl,hu⟩ := hy
  norm_num [envelope,show Finset.range (3+1) = {0,1,2,3} by decide,
    erase_insert_of_ne,Nat.factorial,abs_of_nonneg (by linarith : 0 ≤ y),
    abs_of_nonpos (by linarith : y-1 ≤ 0),abs_of_nonpos (by linarith : y-2 ≤ 0),
    abs_of_nonpos (by linarith : y-3 ≤ 0)]
  have he := mul_nonneg (by linarith : 0 ≤ y-3/4)
    (by nlinarith : 0 ≤ 9/16+3/4*y-y^2/3)
  have hc := mul_le_mul (by nlinarith : 3/8 ≤ y*(1-y/2))
    (by linarith : 2/3 ≤ 1-y/3) (by norm_num) (by nlinarith)
  have hm := mul_nonneg (by nlinarith : 0 ≤ y*(1-y)) (by linarith : 0 ≤ 1-y/3)
  nlinarith only [he,hc,hm]

end Whitney.Sendov
