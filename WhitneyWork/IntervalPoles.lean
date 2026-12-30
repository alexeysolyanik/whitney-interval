import WhitneyLean
import WhitneyWork.IntervalMovingEnd

/-! The kernel z F(z) has no strict interior minimum below both
endpoint values. We use a quotient of two finite sums. -/
open Set Topology Polynomial Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

variable {n i : ℕ} {u x y t : ℝ} {S : Finset ℕ}
def support (n : ℕ) := (indices n).erase (middle n)
def pole (i : ℕ) (x : ℝ) := 1/((i:ℝ)-x)
def totalPole (S : Finset ℕ) (x : ℝ) := ∑ i ∈ S, pole i x
def squares (S : Finset ℕ) (x : ℝ) := ∑ i ∈ S, pole i x ^ 2
def hazard (S : Finset ℕ) (x : ℝ) := totalPole S x - squares S x / totalPole S x

theorem on_grid (hi : i ∈ support n) : 1 ≤ (i:ℝ) ∧ (i:ℝ) ≤ n := by
  obtain ⟨hl,hu⟩ := mem_indices.mp (Finset.mem_of_mem_erase hi)
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem poles_pos (hi : i ∈ support n) (hx : x < 1) : 0 < pole i x :=
  one_div_pos.mpr (sub_pos.mpr (hx.trans_le (on_grid hi).1))

theorem poles_mono (hi : i ∈ support n) (hxy : x ≤ y) (hy : y < 1) :
    pole i x ≤ pole i y := one_div_le_one_div_of_le
  (sub_pos.mpr (hy.trans_le (on_grid hi).1)) (sub_le_sub_left hxy _)

theorem support_one (hn : 9 ≤ n) : 1 ∈ support n := by
  apply Finset.mem_erase.mpr
  refine ⟨?_,mem_indices.mpr ⟨zero_lt_one,by omega⟩⟩
  unfold middle
  omega

theorem tot_pos (hn : 9 ≤ n) (hx : x < 1) :
    0 < totalPole (support n) x :=
  Finset.sum_pos (fun _ hi => poles_pos hi hx) ⟨1,support_one hn⟩

theorem tot_mono (hxy : x ≤ y) (hy : y < 1) :
    totalPole (support n) x ≤ totalPole (support n) y :=
  Finset.sum_le_sum fun _ hi => poles_mono hi hxy hy

theorem tot_derivative (hx : x < 1) :
    HasDerivAt (totalPole (support n)) (squares (support n) x) x := by
  refine HasDerivAt.fun_sum (A := fun i z => pole i z) ?_
  intro i hi
  have he := (hasDerivAt_id' x).const_sub (i:ℝ)
  have hp := sub_pos.mpr (hx.trans_le (on_grid hi).1)
  simpa [pole,one_div,div_eq_mul_inv] using! he.inv hp.ne'

theorem phi_poles (hx : x < 1) : psi n x = phi n x * totalPole (support n) x := by
  change -deriv (gridProduct (support n)) x = gridProduct (support n) x * _
  rw [(grid_deriv _ _).deriv,neg_neg,totalPole,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [split_grid hi]
  have hi' : 0 < (i:ℝ) := lt_of_lt_of_le zero_lt_one (on_grid hi).1
  have hx' := sub_pos.mpr (hx.trans_le (on_grid hi).1)
  unfold recip pole
  field_simp

theorem hazard_mono (hn : 9 ≤ n) (hxy : x ≤ y) (hy : y < 1) :
    hazard (support n) x ≤ hazard (support n) y := by
  let S := support n
  let A := totalPole S x
  let B := totalPole S y
  let P := squares S x
  let Q := squares S y
  have hx := hxy.trans_lt hy
  have ha : 0 < A := tot_pos hn hx
  have hb : 0 < B := tot_pos hn hy
  have hk (i : ℕ) (hi : i ∈ S) :
      A*(pole i x+pole i y) ≤ A*B + P := by
    have hm : A-pole i x ≤ B-pole i y := by
      unfold A B totalPole
      rw [← Finset.sum_erase_eq_sub hi,← Finset.sum_erase_eq_sub hi]
      exact Finset.sum_le_sum fun j hj => poles_mono (Finset.mem_of_mem_erase hj) hxy hy
    have he : (pole i x)^2 ≤ P := Finset.single_le_sum (f := fun j => pole j x ^2)
      (fun _ _ => sq_nonneg _) hi
    linarith only [mul_le_mul_of_nonneg_left hm ha.le,sq_nonneg (A-pole i x),he]
  have hd : A*(Q-P) ≤ (A*B+P)*(B-A) := by
    have e : B-A = ∑ i ∈ S, (pole i y-pole i x) := by
      rw [Finset.sum_sub_distrib];rfl
    have g : Q-P = ∑ i ∈ S, (pole i y^2-pole i x^2) := by
      rw [Finset.sum_sub_distrib];rfl
    rw [e,g,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hf := mul_le_mul_of_nonneg_right (hk i hi) (sub_nonneg.mpr (poles_mono hi hxy hy))
    linarith only [hf]
  change A-P/A ≤ B-Q/B
  field_simp
  linarith only [hd]

theorem hazard_nonneg (hn : 9 ≤ n) (hx : x < 1) : 0 ≤ hazard (support n) x := by
  have he := tot_pos hn hx
  apply sub_nonneg.mpr
  rw [div_le_iff₀ he]
  conv_rhs => rhs;unfold totalPole
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun j => pole j x) (fun _ hj => (poles_pos hj hx).le) hi) (poles_pos hi hx).le

theorem psi_derivative (hn : 9 ≤ n) (hx : x < 1) :
    HasDerivAt (psi n) (-(psi n x)*hazard (support n) x) x := by
  have h := (phi_deriv n x).mul (tot_derivative (n := n) hx)
  have e : psi n =ᶠ[nhds x] (fun t => phi n t * totalPole (support n) t) :=
    Filter.eventually_of_mem (gt_mem_nhds hx) fun z hz => phi_poles hz
  have he := tot_pos hn hx
  convert h.congr_of_eventuallyEq e using 1
  rw [hazard,phi_poles hx]
  field_simp
  ring

end Whitney.Maximum.Flow
