import WhitneyLean
import WhitneyWork.MaximumTangents
import WhitneyWork.MaximumMoving

open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Shift

variable {n : ℕ} {f : ℝ → ℝ} {a b d p q t x y z : ℝ}

theorem expanded (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    (derivative (interpolant n u)).eval t = deriv (fullProduct n) t * u 0 -
      ∑ i ∈ indices n, u i / (i:ℝ) * tangentAt n i t := by
  have he := derivative_gap n u t
  rw [interpolant_derivative] at he
  simp only [drift,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at he
  unfold tangentAt
  linarith only [he]

theorem Zone.slope_cost (Z : Zone n p q t) {u : ℕ → ℝ}
    (hu : ∀ i ≤ n, |u i| ≤ h n i * Kryakin.alpha n i) :
    |(derivative (interpolant n u)).eval q -
    phi n t * (derivative (interpolant n u)).eval p| ≤ 2/5*(harmonicSum n)^2*t := by
  have h0 : |u 0| ≤ 1 := by
    have hu0 := hu 0 (Nat.zero_le _)
    simp [h] at hu0
    exact hu0.trans (alpha_bounds n 0).2
  have hh := (harmonic_large Z.hn).1
  let V := fun i => u i / (i:ℝ) * (tangentAt n i q - phi n t*tangentAt n i p)
  have he : (derivative (interpolant n u)).eval q -
      phi n t * (derivative (interpolant n u)).eval p =
      (deriv (fullProduct n) q - phi n t * deriv (fullProduct n) p)*u 0 -
        ∑ i ∈ indices n, V i := by
    rw [expanded,expanded]
    simp only [V,mul_sub,Finset.sum_sub_distrib,mul_left_comm (_ / _) (phi n t),
      ← Finset.mul_sum]
    ring
  have hs : |∑ i ∈ indices n, V i| ≤ 153/100 * ((harmonicSum n+12/5)*t) := by
    have hp : 0 ≤ (harmonicSum n+12/5)*t := mul_nonneg (by linarith) Z.ht.1
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (charge_total Z.hn) hp))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hj := (mem_indices.mp hi).2
    unfold V charge
    rw [abs_mul,abs_div,Nat.abs_cast]
    exact mul_le_mul (div_le_div_of_nonneg_right (hu i hj) (Nat.cast_nonneg _))
      (Z.tangent_price hi) (abs_nonneg _) (div_nonneg
        (mul_nonneg (node_safe hj).1 (alpha_bounds n i).1) (Nat.cast_nonneg _))
  have hc : 5/3 + 153/100*(harmonicSum n+12/5) ≤ 2/5 * (harmonicSum n)^2 := by
    nlinarith only [hh,sq_nonneg (harmonicSum n-61/10)]
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hl := (mul_le_of_le_one_right (abs_nonneg _) h0).trans Z.full_cost
  linarith only [hl,hs,mul_le_mul_of_nonneg_right hc Z.ht.1]

theorem coord_range (hn : 250 ≤ n) (hz : z ∈ Icc (0:ℝ) (1/2)) (hx : x ∈ Icc z 1) :
    coord n x z ∈ Icc (0:ℝ) x := by
  have hn' : 250 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh : 0 < h n z := by linarith [(safe hn hz).1]
  refine ⟨div_nonneg (sub_nonneg.mpr hx.1) hh.le,(div_le_iff₀ hh).mpr ?_⟩
  have hu : z/n ≤ z := (div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by nlinarith [hz.1])
  have he := mul_le_of_le_one_left (div_nonneg hz.1 (Nat.cast_nonneg (α := ℝ) n)) hx.2
  unfold h
  linarith

theorem make_zone (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9)
    (hx : x ∈ Icc (0:ℝ) (1/8)) (hy : y ∈ Icc x 1) (hz : z ∈ Icc (0:ℝ) x)
    (ha : harmonicSum n*x ≤ 7/10) :
    Zone n (coord n x z) (coord n y z) (coord n y x) := by
  have hx' : x ∈ Icc (0:ℝ) (1/2) := ⟨hx.1,by linarith [hx.2]⟩
  have hz' : z ∈ Icc (0:ℝ) (1/2) := ⟨hz.1,hz.2.trans hx'.2⟩
  have hp := coord_range hn hz' (x := x) ⟨hz.2,by linarith [hx.2]⟩
  have hq := coord_range hn hz' (x := y) ⟨hz.2.trans hy.1,hy.2⟩
  have ht := coord_range hn hx' hy
  refine ⟨hn,hh,⟨hp.1,hp.2.trans hx.2⟩,?_,⟨ht.1,ht.2.trans hy.2⟩,hq.2.trans hy.2,?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hp.2 (by linarith [(harmonic_large hn).1])).trans ha
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₀ : 0 < h n z := by linarith [(safe hn hz').1]
  have h₁ : 0 < h n x := by linarith [(safe hn hx').1]
  have he : h n z - (x-z)/n = h n x := by unfold h;ring
  unfold coord
  field_simp
  unfold h
  field_simp
  ring

theorem transport (H : Normalized n f) (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9)
    (hx : x ∈ Icc (0:ℝ) (1/8)) (hy : y ∈ Icc x 1)
    (ha : harmonicSum n*x ≤ 7/10) :
    |value n f y x - phi n (coord n y x) * value n f x x| ≤
      41/100 * (harmonicSum n*x) * (harmonicSum n*(y-x)) := by
  rcases hx.1.eq_or_lt with he|hx0
  · rw [← he,value_zero H.toZeroMeans,value_zero H.toZeroMeans]
    norm_num
  have hx' : x ∈ Icc (0:ℝ) (1/2) := ⟨hx.1,by linarith [hx.2]⟩
  let t := coord n y x
  let V := fun r => value n f y r - phi n t * value n f x r
  let V' := fun r => speedAt n f y r - phi n t * speedAt n f x r
  have hc : ContinuousOn V (Icc 0 x) := ((value_cont H.toZeroMeans hn y).sub
    (continuousOn_const.mul (value_cont H.toZeroMeans hn x))).mono (Icc_subset_Icc_right hx'.2)
  have hd : ∀ r ∈ Ioo (0:ℝ) x, HasDerivAt V (V' r) r := by
    intro r hr
    have hr' : r ∈ Ioo (0:ℝ) (1/2) := ⟨hr.1,hr.2.trans_le hx'.2⟩
    exact (value_speed H.toZeroMeans hn hr' y).sub
      ((value_speed H.toZeroMeans hn hr' x).const_mul _)
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope V V' hx0 hc hd
  have hr' : r ∈ Icc (0:ℝ) (1/2) := ⟨hr.1.le,hr.2.le.trans hx'.2⟩
  have hp : 0 < h n r := by linarith [(safe hn hr').1]
  have ht := (make_zone hn hh hx hy (Ioo_subset_Icc_self hr) ha).slope_cost
    (u := prices n f r) (fun _ hj => price_bound H hn hr' hj)
  have hlim : t ≤ 250/249*(y-x) := by
    have hs := (safe hn hx').1
    refine (div_le_iff₀ (by linarith : 0 < h n x)).mpr ?_
    linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hy.1)]
  have he' : |V' r| ≤ 41/100*harmonicSum n^2*(y-x) := by
    unfold V' speedAt
    rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    refine ht.trans ?_
    have h₀ := mul_nonneg (sq_nonneg (harmonicSum n)) (sub_nonneg.mpr hy.1)
    unfold t at hlim
    linarith only [mul_le_mul_of_nonneg_left hlim (sq_nonneg (harmonicSum n)),
      mul_le_mul_of_nonneg_left (safe hn hr').1 h₀,h₀]
  have hv : V 0 = 0 := by simp [V,value_zero H.toZeroMeans]
  rw [hv,sub_zero,sub_zero,eq_div_iff hx0.ne'] at he
  change |V x| ≤ _
  rw [← he,abs_mul,abs_of_pos hx0]
  linarith only [mul_le_mul_of_nonneg_right he' hx0.le]

end Shift
end Whitney.Maximum
