import WhitneyLean
import WhitneyWork.IntervalGridCosts

/-! Appendix C. Integrate the secant of 1/u against each member of
the normalized Bernstein basis. -/
open scoped Interval
open Set MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow.TwoGrids

variable {x y z : ℝ} {d i : ℕ}

theorem secant (hx : 0 < x) (hy : 0 < y) (hz : z ∈ Icc (0:ℝ) 1) :
    1 ≤ (x+(y-x)*z)*((1-z)/x+z/y) := by
  have he : (x+(y-x)*z)*((1-z)/x+z/y) =
      1+z*(1-z)*(y-x)^2/(x*y) := by field_simp;ring
  rw [he]
  have h₀ := hz.1
  have h₁ := sub_nonneg.mpr hz.2
  exact le_add_of_nonneg_right (by positivity)

theorem beta_add (i j : ℕ) :
    betaIntegral i (j+1) + betaIntegral (i+1) j = betaIntegral i j := by
  unfold betaIntegral
  rw [←intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [pow_succ,pow_succ]
  ring

theorem moments (hi : i ≤ d) :
    (d.choose i:ℝ)*betaIntegral i (d-i+1)=((d:ℝ)+1-i)/(((d:ℝ)+1)*(d+2)) ∧
    (d.choose i:ℝ)*betaIntegral (i+1) (d-i)=((i:ℝ)+1)/(((d:ℝ)+1)*(d+2)) := by
  have hb := beta_step i (d-i)
  have hc := beta_choose i (d-i)
  rw [Nat.cast_sub hi] at hb hc
  rw [Nat.add_sub_of_le hi,add_sub_cancel] at hc
  have h := beta_add i (d-i)
  rw [←h,mul_add] at hc
  have h₀ : (d:ℝ)+1 ≠ 0 := by positivity
  have h₁ : (d:ℝ)+2 ≠ 0 := by positivity
  field_simp at hc
  constructor
  · field_simp
    linear_combination ((d:ℝ)+1-i)*hc + ((d:ℝ)+1)*(d.choose i:ℝ)*hb
  · field_simp
    linear_combination ((i:ℝ)+1)*hc - ((d:ℝ)+1)*(d.choose i:ℝ)*hb

def basis (d i : ℕ) (z : ℝ) := (d.choose i:ℝ)*z^i*(1-z)^(d-i)
theorem secant_basis (hi : i ≤ d) (x y : ℝ) :
    (∫ z in (0:ℝ)..1, basis d i z*((1-z)/x+z/y)) =
      (((d:ℝ)+1-i)/x+((i:ℝ)+1)/y)/(((d:ℝ)+1)*(d+2)) := by
  have h : (fun z => basis d i z*((1-z)/x+z/y)) = fun z =>
      (d.choose i:ℝ)/x*(z^i*(1-z)^(d-i+1))+(d.choose i:ℝ)/y*(z^(i+1)*(1-z)^(d-i)) := by
    funext z
    unfold basis
    rw [pow_succ,pow_succ]
    ring
  rw [h,intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change (d.choose i:ℝ)/x*betaIntegral i (d-i+1)+(d.choose i:ℝ)/y*betaIntegral (i+1) (d-i) = _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,(moments hi).1,(moments hi).2]
  ring

def major (d : ℕ) (M : ℕ → ℝ) (z : ℝ) :=
  ∑ i ∈ Finset.range (d+1), M i * basis d i z

def secantCost (d : ℕ) (M : ℕ → ℝ) (x y : ℝ) :=
  (y-x)/(((d:ℝ)+1)*(d+2)) *
    ∑ i ∈ Finset.range (d+1), M i * (((d:ℝ)+1-i)/x+((i:ℝ)+1)/y)

theorem secant_bound {F : ℝ → ℝ} {M : ℕ → ℝ} (hx : 0 < x) (hy : x < y)
    (hc : ContinuousOn F (Icc x y))
    (h : ∀ z ∈ Icc (0:ℝ) 1, (x+(y-x)*z)*|F (x+(y-x)*z)| ≤ major d M z) :
    (∫ u in x..y, |F u|) ≤ secantCost d M x y := by
  have h₀ := sub_pos.mpr hy
  have h₁ := hx.trans hy
  have hm : MapsTo (fun z => x+(y-x)*z) (Icc (0:ℝ) 1) (Icc x y) :=
    fun z hz => ⟨le_add_of_nonneg_right (mul_nonneg h₀.le hz.1),
      by linarith [mul_le_of_le_one_right h₀.le hz.2]⟩
  have hi (i : ℕ) (_ : i ∈ Finset.range (d+1)) :
      IntervalIntegrable (fun z : ℝ => M i*(basis d i z*((1-z)/x+z/y))) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold basis;fun_prop) _ _
  have he := cell_substitution (fun u => |F u|) x h₀
  rw [show x+(y-x)=y by ring] at he
  rw [he]
  calc
    _ ≤ (y-x)*∫ z in (0:ℝ)..1, ∑ i ∈ Finset.range (d+1),
        M i*(basis d i z*((1-z)/x+z/y)) := by
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
        ((hc.abs.comp (by fun_prop) hm).intervalIntegrable_of_Icc zero_le_one)
        (Continuous.intervalIntegrable (by unfold basis; fun_prop) _ _) ?_) h₀.le
      intro z hz
      have hp := mul_le_mul_of_nonneg_right (h z hz)
        (add_nonneg (div_nonneg (sub_nonneg.mpr hz.2) hx.le) (div_nonneg hz.1 h₁.le))
      simp only [major,Finset.sum_mul,mul_assoc] at hp
      refine le_trans ?_ hp
      rw [mul_left_comm]
      exact le_mul_of_one_le_right (abs_nonneg _) (secant hx h₁ hz)
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum hi,secantCost,Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hidx => ?_
      rw [intervalIntegral.integral_const_mul,secant_basis (Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx))]
      ring

end Whitney.Maximum.Flow.TwoGrids
