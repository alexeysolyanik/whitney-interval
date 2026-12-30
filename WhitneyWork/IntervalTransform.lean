import WhitneyLean
import WhitneyWork.IntervalRectangle

open scoped Interval
open Set MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow.TwoGrids

variable {a b c d t : ℝ} {w g k : ℝ → ℝ}

theorem left_section {F : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d)) {x : ℝ} (hx : x ∈ Icc a b) :
    ContinuousOn (F x) (Icc c d) :=
  hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨hx,hy⟩)

theorem right_section {F : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d)) {y : ℝ} (hy : y ∈ Icc c d) :
    ContinuousOn (fun x => F x y) (Icc a b) :=
  hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx,hy⟩)

theorem integrate (hcd : c ≤ d) {F : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun x => ∫ y in c..d, F x y) (Icc a b) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  simp only [intervalIntegral.integral_of_le hcd, ←integral_Icc_eq_integral_Ioc]
  apply continuousOn_of_dominated (bound:=fun _ => B)
  · exact fun x hx => (left_section hc hx).aestronglyMeasurable measurableSet_Icc
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact hB (x,y) ⟨hx,hy⟩
  · exact integrableOn_const (measure_Icc_lt_top.ne)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact right_section hc hy

def transform (w k : ℝ → ℝ) (c d u : ℝ) :=
  ∫ r in c..d, dilated w (r/c) u * k r

theorem stretch (hc : 0 < c) (hd : d ≤ 2*c) {r : ℝ} (hr : r ∈ Icc c d) :
    1 ≤ r/c ∧ r/c ≤ 2 :=
  ⟨(one_le_div hc).mpr hr.1,(div_le_iff₀ hc).mpr (hr.2.trans hd)⟩

theorem stretch_mem (ht : 0 < t) (hc : 0 < c) (hd : d ≤ 2*c)
    {r a : ℝ} (hr : r ∈ Icc c d) (ha : a ∈ Icc t 1) :
    r/c*a ∈ Icc t 2 := by
  obtain ⟨h,h'⟩ := stretch hc hd hr
  have hp := ht.trans_le ha.1
  exact ⟨ha.1.trans (le_mul_of_one_le_left hp.le h),
    (mul_le_of_le_one_right (by linarith) ha.2).trans h'⟩

theorem box₁ (ht : 0 < t) (hc : 0 < c) (hd : d ≤ 2*c) (hk : ContinuousOn k (Icc c d))
    (hg : ContinuousOn g (Icc t 2)) :
    ContinuousOn (Function.uncurry fun a r => k r * g (r/c*a)) (Icc t 1 ×ˢ Icc c d) := by
  apply ContinuousOn.mul (hk.comp continuousOn_snd (fun x (hx : x ∈ Icc t 1 ×ˢ Icc c d) => hx.2))
  exact hg.comp ((continuousOn_snd.div_const c).mul continuousOn_fst)
    (fun _ hx => stretch_mem ht hc hd hx.2 hx.1)

theorem box₂ (ht : 0 < t) (hc : 0 < c) (hw : Weight t w) (hk : ContinuousOn k (Icc c d)) :
    ContinuousOn (Function.uncurry fun u r => dilated w (r/c) u * k r)
      (Icc t 2 ×ˢ Icc c d) := by
  apply ContinuousOn.mul _ (hk.comp continuousOn_snd (fun x (hx : x ∈ Icc t 2 ×ˢ Icc c d) => hx.2))
  refine ContinuousOn.div ?_ continuousOn_fst (fun _ hx => (ht.trans_le hx.1.1).ne')
  exact hw.cont.comp_continuousOn (continuousOn_fst.div (continuousOn_snd.div_const c)
    (fun _ hx => (div_pos (hc.trans_le hx.2.1) hc).ne'))

theorem transform_cont (ht : 0 < t) (hc : 0 < c) (he : c ≤ d)
    (hw : Weight t w) (hk : ContinuousOn k (Icc c d)) :
    ContinuousOn (transform w k c d) (Icc t 2) :=
  integrate he (box₂ ht hc hw hk)

theorem transform_eq (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 < c) (he : c ≤ d) (hd : d ≤ 2*c)
    (hw : Weight t w) (hk : ContinuousOn k (Icc c d)) (hg : ContinuousOn g (Icc t 2)) :
    (∫ a in t..1, w a/a * ∫ r in c..d, k r * g (r/c*a)) =
      ∫ u in t..2, transform w k c d u * g u := by
  have h₁ := box₁ ht hc hd hk hg
  have h₂ := box₂ ht hc hw hk
  have ha : ContinuousOn (Function.uncurry fun a r => w a/a * (k r * g (r/c*a)))
      (Icc t 1 ×ˢ Icc c d) :=
    ((hw.cont.comp_continuousOn continuousOn_fst).div continuousOn_fst
      (fun x (hx : x ∈ Icc t 1 ×ˢ Icc c d) => (ht.trans_le hx.1.1).ne')).mul h₁
  have hb : ContinuousOn (Function.uncurry fun u r => dilated w (r/c) u * k r * g u)
      (Icc t 2 ×ˢ Icc c d) := h₂.mul (hg.comp continuousOn_fst (fun _ hx => hx.1))
  simp only [transform,← intervalIntegral.integral_const_mul,←intervalIntegral.integral_mul_const]
  rw [swap ht' he ha,swap (show t ≤ 2 by linarith) he hb]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le he]
  intro r hr
  obtain ⟨hl,hu⟩ := stretch hc hd hr
  have h := dilate ht ht' hw hl hu (g:=fun u => k r * g u) (continuousOn_const.mul hg)
  simpa only [mul_assoc] using h

end Whitney.Maximum.Flow.TwoGrids
