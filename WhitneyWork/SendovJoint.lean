import WhitneyLean
import WhitneyWork.SendovEndpoint
import WhitneyWork.SendovInterpolation

/-! The zeroth Lagrange term must be retained until the last inequality.
The grid has N + 1 points. We work on [0,1] and write x = y / N.
The hypothesis on the remaining nodes is just one weighted sum.
-/

open Finset Set Polynomial
noncomputable section
namespace Whitney.Sendov

variable {N : ℕ} {y : ℝ} {g : ℝ → ℝ}

def positiveNodes (N : ℕ) := (Finset.range (N+1)).erase 0

def reciprocal (j : ℕ) : ℝ := 1 / j

def nodeTerm (N : ℕ) (g : ℝ → ℝ) (i : ℕ) : ℝ :=
  g (Kryakin.node N i) * reciprocal i *
    ∏ j ∈ (positiveNodes N).erase i, (j:ℝ) / ((j:ℝ) - i)

theorem reciprocal_mem (i : ℕ) (hi : i ∈ positiveNodes N) :
    reciprocal i ∈ Icc (0:ℝ) 1 := by
  have hn : i ≠ 0 := (mem_erase.mp hi).1
  exact ⟨by unfold reciprocal; positivity,
    div_le_one_of_le₀ (Nat.one_le_cast.mpr (by omega)) (by positivity)⟩

private theorem factor (hN : 0 < N) (i j : ℕ) (hj : j ≠ 0) :
    eval (y / N) (Lagrange.basisDivisor (Kryakin.node N i) (Kryakin.node N j)) =
      (j:ℝ) / ((j:ℝ) - i) * (1 - y * reciprocal j) := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  have hz : (j:ℝ) ≠ 0 := by positivity
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, Kryakin.node,
    ← sub_div, inv_div, reciprocal]
  rw [show (i:ℝ)-j = -(j-i:ℝ) by ring,div_neg]
  simp only [div_eq_mul_inv]
  field_simp
  ring

theorem expand_first (hN : 0 < N) (g : ℝ → ℝ) (y : ℝ) :
    (interp (N+1) g).eval (y / N) =
      cardZero (positiveNodes N) reciprocal y * g 0 +
      y * ∑ i ∈ positiveNodes N, nodeTerm N g i * cardZero ((positiveNodes N).erase i) reciprocal y := by
  have h0 : 0 ∈ Finset.range (N+1) := mem_range.mpr (by omega)
  simp only [interp,Nat.add_sub_cancel,Lagrange.interpolate_apply,eval_finsetSum,
    Lagrange.basis,eval_mul,eval_C,eval_prod]
  rw [← add_sum_erase _ _ h0]
  congr 1
  · have ee : Kryakin.node N 0 = 0 := by simp [Kryakin.node]
    rw [mul_comm,ee]
    congr 1
    unfold cardZero positiveNodes
    apply prod_congr rfl
    intro j hj
    have hz : j ≠ 0 := (mem_erase.mp hj).1
    have hj0 : (j:ℝ) ≠ 0 := by positivity
    simpa [ee,hj0] using factor (y := y) hN 0 j hz
  · rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi0 : i ≠ 0 := (mem_erase.mp hi).1
    have hzi : 0 ∈ (Finset.range (N+1)).erase i := mem_erase.mpr ⟨Ne.symm hi0,h0⟩
    rw [← mul_prod_erase _ _ hzi,erase_right_comm]
    have ef : eval (y/N) (Lagrange.basisDivisor (Kryakin.node N i) (Kryakin.node N 0)) =
        y * reciprocal i := by
      simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, Kryakin.node,
        Nat.cast_zero, zero_div, sub_zero, reciprocal,inv_div]
      field_simp
    rw [ef]
    have ep : (∏ j ∈ (positiveNodes N).erase i,
        eval (y/N) (Lagrange.basisDivisor (Kryakin.node N i) (Kryakin.node N j))) =
        (∏ j ∈ (positiveNodes N).erase i, (j:ℝ) / ((j:ℝ) - i)) *
          cardZero ((positiveNodes N).erase i) reciprocal y := by
      unfold cardZero
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun j hj => factor hN i j (mem_erase.mp (mem_of_mem_erase hj)).1
    change g _ * (_ * (∏ j ∈ (positiveNodes N).erase i, _)) = _
    rw [ep]
    unfold nodeTerm
    ring

theorem interpolation_first {φ ε : ℝ} (hN : 0 < N) (hy : y ∈ Icc (0:ℝ) 1)
    (hzero : |g 0| ≤ 1) (hφ : φ ≤ cardZero (positiveNodes N) reciprocal y)
    (hx : |g (y/N) - φ * g 0| ≤ φ + ε)
    (hnodes : ∑ i ∈ positiveNodes N, |nodeTerm N g i| ≤ ∑ i ∈ positiveNodes N, reciprocal i) :
    |g (y/N) - (interp (N+1) g).eval (y/N)| ≤ 1 + ε := by
  let s := positiveNodes N
  let p := cardZero s reciprocal y
  let q := fun i => cardZero (s.erase i) reciprocal y
  let a := nodeTerm N g
  have h1 : 1 ∈ s := mem_erase.mpr ⟨by decide,mem_range.mpr (by omega)⟩
  have hmajor := (one_sum_iff (d := reciprocal) (b := fun i => |a i|) h1
    (by norm_num [reciprocal]) reciprocal_mem (fun i _ => abs_nonneg _)).mpr hnodes y hy
  change p + y * ∑ i ∈ s, |a i| * q i ≤ 1 at hmajor
  have he : |g (y/N) - p * g 0| ≤ p + ε := by
    have h : |(p-φ)*g 0| ≤ p-φ := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hφ)]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hφ) hzero
    rw [show g (y/N) - p*g 0 = g (y/N) - φ*g 0 - (p-φ)*g 0 by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hc : |y * ∑ i ∈ s, a i * q i| ≤ y * ∑ i ∈ s, |a i| * q i := by
    rw [abs_mul,abs_of_nonneg hy.1]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hy.1
    apply sum_le_sum
    intro i hi
    have hq : 0 ≤ q i := (product_bounds (s := s.erase i) (d := reciprocal)
      (fun j hj => reciprocal_mem j (mem_of_mem_erase hj)) hy).1
    rw [abs_mul,abs_of_nonneg hq]
  rw [expand_first hN, ← sub_sub]
  exact (abs_sub _ _).trans (by change |g (y/N)-p*g 0| + |y * ∑ i ∈ s, a i * q i| ≤ _; linarith)

end Whitney.Sendov
