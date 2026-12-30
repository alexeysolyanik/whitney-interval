import WhitneyLean
import WhitneyWork.IntervalUniformError
import WhitneyWork.IntervalOrdinates

/-! A polynomial enclosure with an absolute error controls one
subinterval of each integral of the two-grid correction. -/
open scoped Interval
open Set MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow.TwoGrids

variable {F : ℝ → ℝ} {M p : ℕ → ℝ} {x y z e a b c : ℝ} {d : ℕ}

theorem coeff_error (hz : z ∈ Icc (0:ℝ) 1)
    (h : ∀ i ≤ d, |p i|+e*unity d i ≤ M i*unity d i) :
    |bernValue d p z|+e ≤ major d M z := by
  have he : e = ∑ i ∈ Finset.range (d+1), e*unity d i*(z^i*(1-z)^(d-i)) := by
    conv_lhs => rw [← mul_one e, ← one_repr d z]
    simp only [bernValue,Finset.mul_sum,mul_assoc]
  rw [he]
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl).trans ?_
  rw [←Finset.sum_add_distrib,major]
  refine Finset.sum_le_sum fun i hi => ?_
  have h₀ := mul_nonneg (pow_nonneg hz.1 i) (pow_nonneg (sub_nonneg.mpr hz.2) (d-i))
  rw [abs_mul,abs_of_nonneg h₀,← add_mul]
  have h₁ := mul_le_mul_of_nonneg_right (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) h₀
  simpa only [unity,basis,mul_assoc] using h₁

theorem panel (hx : 0 < x) (hy : x < y) (hc : ContinuousOn F (Icc x y))
    (hf : encloses (fun v => let u := x+(y-x)*((v+1)/2); u*F u) (powers d p) e)
    (h : ∀ i ≤ d, |cellCoefficients d p (-1) 2 i|+e*unity d i ≤ M i*unity d i) :
    (∫ u in x..y, |F u|) ≤ secantCost d M x y := by
  apply secant_bound hx hy hc
  intro z hz
  have hs : -1+2*z ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have he := hf _ hs
  dsimp only at he
  rw [show (-1+2*z+1)/2=z by ring,cell_from_powers] at he
  have hp := hx.trans_le (le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hy).le hz.1))
  have ha := abs_sub_le ((x+(y-x)*z)*F (x+(y-x)*z)) (bernValue d (cellCoefficients d p (-1) 2) z) 0
  simp only [sub_zero] at ha
  have hu := ha.trans (add_le_add he le_rfl)
  rw [abs_mul,abs_of_pos hp,add_comm e] at hu
  exact hu.trans (coeff_error hz h)

def BoundedArea (F : ℝ → ℝ) (x y c : ℝ) :=
  ContinuousOn F (Icc x y) ∧ x ≤ y ∧ (∫ u in x..y, |F u|) ≤ c

theorem BoundedArea.join (ha : BoundedArea F x y a) (hb : BoundedArea F y z b)
    (h : a+b ≤ c) : BoundedArea F x z c := by
  refine ⟨?_,ha.2.1.trans hb.2.1,?_⟩
  · have hh := ha.1.union_of_isClosed hb.1 isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc ha.2.1 hb.2.1] at hh
    exact hh
  · rw [←intervalIntegral.integral_add_adjacent_intervals
      (ha.1.abs.intervalIntegrable_of_Icc ha.2.1)
      (hb.1.abs.intervalIntegrable_of_Icc hb.2.1)]
    exact (add_le_add ha.2.2 hb.2.2).trans h

theorem price_bound {n : ℕ} {K : ℕ → ℝ → ℝ} {A : ℕ → ℝ}
    (h : ∀ i ≤ n, BoundedArea (K i) x y (A i))
    (hc : (∑ i ∈ Finset.range (n+1), price n i*A i) ≤ a) : priceIntegral n x y K ≤ a := by
  unfold priceIntegral
  refine le_trans (Finset.sum_le_sum ?_) hc
  intro i hi
  have hp : 0 ≤ price n i := by
    unfold price
    split
    · norm_num
    · exact (alpha_bounds n i).1
  exact mul_le_mul_of_nonneg_left (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2.2 hp

end Whitney.Maximum.Flow.TwoGrids
