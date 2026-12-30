import WhitneyLean
import WhitneyWork.IntervalMotion

/-! A one-variable majorant for the difference between two moving values.
The slope inequality is separated from the motion of the interpolant. -/
open scoped Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow
open Shift
variable {n : ℕ} {f : ℝ → ℝ} {a b d x y t u c : ℝ}

theorem integrate_domination {V V' W W' : ℝ → ℝ} (hx : 0 ≤ x)
    (cv : ContinuousOn V (Icc 0 x)) (cw : ContinuousOn W (Icc 0 x))
    (dv : ∀ z ∈ Ioo (0:ℝ) x, HasDerivAt V (V' z) z)
    (dw : ∀ z ∈ Ioo (0:ℝ) x, HasDerivAt W (W' z) z)
    (h : ∀ z ∈ Ioo (0:ℝ) x, |V' z| ≤ -W' z) : |V x-V 0| ≤ W 0-W x := by
  rcases hx.eq_or_lt with rfl|hp
  · simp
  obtain ⟨z,hz,h₁⟩ := exists_hasDerivAt_eq_slope (fun r => V r+W r)
    (fun r => V' r+W' r) hp (cv.add cw) (fun r hr => (dv r hr).fun_add (dw r hr))
  obtain ⟨w,hw,h₂⟩ := exists_hasDerivAt_eq_slope (fun r => V r-W r)
    (fun r => V' r-W' r) hp (cv.sub cw) (fun r hr => (dv r hr).fun_sub (dw r hr))
  simp only [sub_zero] at h₁ h₂
  rw [eq_div_iff hp.ne'] at h₁ h₂
  rw [abs_le]
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp (h z hz)).2 hx
  have h₄ := mul_le_mul_of_nonneg_right (abs_le.mp (h w hw)).1 hx
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

def slope_test (n : ℕ) (u t : ℝ) (F : ℝ → ℝ) :=
  ∀ p ∈ Icc (0:ℝ) u, ∀ b : ℕ → ℝ,
  (∀ i ≤ n, |b i| ≤ h n i * Kryakin.alpha n i) →
  |(derivative (interpolant n b)).eval (t+h n t*p) - (derivative (interpolant n b)).eval p| ≤
      deriv F (t+h n t*p) - deriv F p

def inc (n : ℕ) (t : ℝ) (F : ℝ → ℝ) (p : ℝ) :=
  F 0-F p+(F (t+h n t*p)-F t)/h n t

theorem inc_diff {F : ℝ → ℝ} (hf : Differentiable ℝ F) (ht : h n t ≠ 0) (p : ℝ) :
    HasDerivAt (inc n t F) (deriv F (t+h n t*p)-deriv F p) p := by
  have hp := (hf p).hasDerivAt
  have hq := (hf (t+h n t*p)).hasDerivAt.comp p
    (((hasDerivAt_id' p).const_mul (h n t)).const_add t)
  convert (hp.const_sub (F 0)).fun_add ((hq.sub_const (F t)).div_const (h n t)) using 1
  · rfl
  field_simp
  ring

theorem coord_recovery (hn : 9 ≤ n) (hx : x ∈ Icc (0:ℝ) (1/2))
    (hy : y = x+h n x*t) {z : ℝ} (hz : z ∈ Icc (0:ℝ) x) :
    coord n y z = t + h n t*coord n x z := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he := (shift_data hn (show z ∈ Icc (0:ℝ) (1/2) from ⟨hz.1,hz.2.trans hx.2⟩)).1
  rw [hy]
  unfold coord
  field_simp
  unfold h
  ring

theorem sweep {F : ℝ → ℝ} (H : Normalized n f) (hn : 9 ≤ n)
    (hx : x ∈ Icc (0:ℝ) (1/2)) (ht : t ∈ Icc (0:ℝ) 1) (hy : y = x+h n x*t)
    (hu : x ≤ u) (hf : Differentiable ℝ F) (test : slope_test n u t F) :
    |value n f y x - value n f x x| ≤ inc n t F x / h n x := by
  have hn' : 9 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu' : 0 < (n:ℝ) := by linarith
  have h₀ := (shift_data hn hx).1
  have ht' : 0 < h n t := by
    unfold h
    exact sub_pos.mpr ((div_lt_one hu').mpr (by linarith [ht.2]))
  let V := fun z => value n f y z - value n f x z
  let V' := fun z => speedAt n f y z - speedAt n f x z
  let W := fun z => inc n t F (coord n x z) / h n x
  let W' := fun z => -(deriv F (coord n y z)-deriv F (coord n x z)) / (h n z)^2
  have sub : Icc (0:ℝ) x ⊆ Icc (0:ℝ) (1/2) := Icc_subset_Icc_right hx.2
  have cv : ContinuousOn V (Icc 0 x) :=
    ((value_cont H.toZeroMeans hn y).sub (value_cont H.toZeroMeans hn x)).mono sub
  have cw : ContinuousOn W (Icc 0 x) := by
    have hc : ContinuousOn (coord n x) (Icc 0 x) :=
      (continuousOn_const.sub continuousOn_id).div
       (show ContinuousOn (h n) (Icc 0 x) by unfold h; fun_prop)
       (fun z hz => (shift_data hn (sub hz)).1.ne')
    have hi : Continuous (inc n t F) :=
      continuous_iff_continuousAt.mpr (fun z => (inc_diff hf ht'.ne' z).continuousAt)
    exact (hi.comp_continuousOn hc).div_const _
  have dv (z : ℝ) (hz : z ∈ Ioo (0:ℝ) x) : HasDerivAt V (V' z) z := by
    have hz' : z ∈ Ioo (0:ℝ) (1/2) := ⟨hz.1,hz.2.trans_le hx.2⟩
    exact (value_speed H.toZeroMeans hn hz' y).fun_sub (value_speed H.toZeroMeans hn hz' x)
  have dw (z : ℝ) (hz : z ∈ Ioo (0:ℝ) x) : HasDerivAt W (W' z) z := by
    have hz' := Ioo_subset_Icc_self hz
    have hp := (shift_data hn (sub hz')).1
    have cd : HasDerivAt (coord n x) (-h n x/(h n z)^2) z := by
      convert coord_speed x hp.ne' using 1
      unfold coord
      field_simp
      unfold h
      field_simp
      ring
    convert ((inc_diff hf ht'.ne' (coord n x z)).comp z cd).div_const (h n x) using 1
    · rfl
    unfold W'
    rw [coord_recovery hn hx hy hz']
    field_simp
  have dom (z : ℝ) (hz : z ∈ Ioo (0:ℝ) x) : |V' z| ≤ -W' z := by
    have hm := Ioo_subset_Icc_self hz
    have hz' := sub hm
    have hp := (shift_data hn hz').1
    have hp' := (safe hn hz').2
    have hq : coord n x z ∈ Icc (0:ℝ) u := by
      refine ⟨div_nonneg (by linarith [hz.2]) hp.le,le_trans ?_ hu⟩
      apply (div_le_iff₀ hp).mpr
      unfold h
      have hh := div_le_self hz.1.le (show (1:ℝ) ≤ n by linarith)
      nlinarith [hx.2,div_nonneg hz.1.le hu'.le]
    have e := test _ hq (prices n f z) (fun _ hi => price_bound H hn hz' hi)
    rw [← coord_recovery hn hx hy hm] at e
    unfold V' speedAt W'
    rw [← sub_div,abs_div,abs_of_pos hp,neg_div,neg_neg]
    exact (div_le_div_of_nonneg_right e hp.le).trans (div_le_div_of_nonneg_left
      ((abs_nonneg _).trans e) (sq_pos_of_pos hp) (by nlinarith))
  have hi := integrate_domination hx.1 cv cw dv dw dom
  simpa [V,W,Shift.value_zero H.toZeroMeans,coord,inc,h] using hi

end Whitney.Maximum.Flow

