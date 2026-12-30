import WhitneyLean
import WhitneyWork.IntervalKernelPanel

/-! Identification of the densities with the differentiated polynomials
in Appendix C, including the two exceptional grid intervals. -/
open scoped Interval
open Set MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow.TwoGrids

variable {n i j : ℕ} {a b t r : ℝ} {w k : ℝ → ℝ}

theorem ratio (hj : j < n) :
    coeff n j / coeff n (j+1) = -((j:ℝ)+1)/(n-j) := by
  have hc : coeff n (j+1) ≠ 0 := left_ne_zero_of_mul_eq_one (factor_diagonal hj)
  have he : (0:ℝ) < (n:ℝ)-j := by exact sub_pos.mpr (by exact_mod_cast hj)
  have hb := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hj.le,Nat.cast_succ] at hb
  rw [div_eq_div_iff hc he.ne',coeff,coeff,pow_succ]
  linear_combination -((-1:ℝ)^j) * hb

def differentiated (n i : ℕ) := deriv (fun v => v*omitted n i v)

theorem differentiated_eq (hi : i ∈ indices n) (r : ℝ) :
    -(i:ℝ) * dd n (factor n r) i = differentiated n i r := by
  have h := (factor_diff n r (mem_indices.mp hi).2).const_mul (-(i:ℝ))
  have hd : HasDerivAt (fun v => v*omitted n i v) (-(i:ℝ)*dd n (factor n r) i) r :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => (factor_omitted v hi).symm)
  exact hd.deriv.symm

theorem raw_formula (hi : i ∈ indices n) (hr : 0 < r) :
    r*(-(1/r^2)*((i:ℝ)*tangent n r i)) = differentiated n i r := by
  rw [←differentiated_eq hi,tangent]
  field_simp

theorem coefficient_formula (hi : i ∈ indices n) (hr : 0 < r) :
    r * base n i r = differentiated n i r - differentiated n (middle n) r := by
  have hm := middle_mem (show 1 ≤ n by have hi' := mem_indices.mp hi;omega)
  have h (k : ℕ) (hk : k ∈ indices n) :
      differentiated n k r =
        phi n r + r*deriv (phi n) r + slope n k*r*pointKernel n k r := by
    have ht := tangent_split hk r
    rw [←differentiated_eq hk]
    unfold tangent at ht
    apply mul_left_cancel₀ hr.ne'
    linear_combination ht
  rw [h i hi,h _ hm,base,ite_eq_right (mem_indices.mp hi).1.ne',
    show slope n (middle n) = 0 by unfold Kryakin.slope;rw [sub_self] ]
  ring

theorem channel_formula (hi : i ∈ indices n) (hr : 0 < r) (j : ℕ) :
    r * channel n j i r =
    if atMiddle n j then differentiated n i r
    else differentiated n i r - differentiated n (middle n) r := by
  unfold channel
  split
  · exact raw_formula hi hr
  · exact coefficient_formula hi hr

theorem zero_formula (n j : ℕ) (r : ℝ) :
    r * channel n j 0 r = if atMiddle n j then 0 else r * deriv (phi n) r := by
  unfold channel
  split <;> simp [base,psi]

theorem outside_weight (h : Weight t w) (hj : 0 < j) (hr : 0 < r) (ht : 0 < t)
    (hu : r ≤ j*a ∨ j*a/t ≤ r) : dilated w (r/j) a * k r = 0 := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have he : a/(r/j) = j*a/r := by field_simp
  have hw : w (a/(r/j)) = 0 := by
    rw [he]
    apply h.vanish
    rcases hu with hs|hs
    · exact Or.inr ((one_le_div hr).mpr hs)
    · exact Or.inl ((div_le_iff₀ hr).mpr (by rw [mul_comm t r];exact (div_le_iff₀ ht).mp hs))
  simp [dilated,hw]

end Whitney.Maximum.Flow.TwoGrids
