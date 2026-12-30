import WhitneyLean
import WhitneyWork.IntervalChannels

/-! Compact rectangles and a change of scale for a continuous weight
vanishing off the indicated interval. -/
open scoped Interval
open Set MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow.TwoGrids

variable {a b c d t : ℝ} {w g : ℝ → ℝ}

theorem swap (hab : a ≤ b) (hcd : c ≤ d) {F : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simp only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd,
    ← integral_Icc_eq_integral_Ioc]
  exact integral_integral_swap hi

structure Weight (t : ℝ) (w : ℝ → ℝ) : Prop where
  cont : Continuous w
  vanish : ∀ a, a ≤ t ∨ 1 ≤ a → w a = 0

def dilated (w : ℝ → ℝ) (c u : ℝ) := w (u/c) / u

theorem dilate (ht : 0 < t) (ht' : t ≤ 1) (hw : Weight t w)
    (hc : 1 ≤ c) (hc' : c ≤ 2) (hg : ContinuousOn g (Icc t 2)) :
    (∫ a in t..1, w a / a * g (c*a)) = ∫ u in t..2, dilated w c u * g u := by
  have hp : 0 < c := by linarith
  have hh : t ≤ c*t := le_mul_of_one_le_left ht.le hc
  have hi := mul_le_of_le_one_right hp.le ht'
  let k := fun u => dilated w c u * g u
  have ck : ContinuousOn k (Icc t 2) :=
    (((hw.cont.comp (continuous_id.div_const c)).continuousOn.div continuousOn_id
      (fun x (hx : x ∈ Icc t 2) => (ht.trans_le hx.1).ne')).mul hg)
  have cut (x y : ℝ) (h : x ≤ y) (hz : y ≤ c*t ∨ c ≤ x) :
      (∫ u in x..y, k u) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=x) (b:=y) (μ:=volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    intro u hu
    have hw' : w (u/c) = 0 := by
      apply hw.vanish
      rcases hz with h₀|h₀
      · exact Or.inl ((div_le_iff₀ hp).mpr (by rw [mul_comm];exact hu.2.trans h₀))
      · exact Or.inr ((one_le_div hp).mpr (h₀.trans hu.1))
    simp [k,dilated,hw']
  have hu : ∀ x y, t ≤ x → x ≤ y → y ≤ 2 → IntervalIntegrable k volume x y :=
    fun x y hx h hy => (ck.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc h
  have h₀ := intervalIntegral.integral_add_adjacent_intervals
    (hu t (c*t) le_rfl hh (hi.trans hc')) (hu _ c hh hi hc')
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hu t c le_rfl (hh.trans hi) hc') (hu c 2 (hh.trans hi) hc' le_rfl)
  rw [cut _ _ hh (Or.inl le_rfl),zero_add] at h₀
  rw [cut _ _ hc' (Or.inr le_rfl),add_zero,←h₀] at h₁
  refine Eq.trans ?_ h₁
  have hv := intervalIntegral.integral_comp_mul_left (a:=t) (b:=1) k hp.ne'
  rw [smul_eq_mul,mul_one] at hv
  rw [← mul_inv_cancel_left₀ hp.ne' (∫ u in c*t..c, k u),← hv,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [k,dilated,mul_div_cancel_left₀ _ hp.ne',div_mul_eq_div_div]
  field_simp

end Whitney.Maximum.Flow.TwoGrids
