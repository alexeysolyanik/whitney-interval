import WhitneyLean
import WhitneyWork.IntervalBernstein

/-! Positive variation is bounded by the positive increments of the
control ordinates, even if the denominator is nonconstant. -/
open Set MeasureTheory Whitney.Kryakin
open scoped Interval
noncomputable section
namespace Whitney.Maximum.Flow

variable {N : ℕ} {a b : ℝ} {w c : ℕ → ℝ} {G F k : ℝ → ℝ}

theorem by_increments (hab : a < b) (hk : ContinuousOn k (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt F (k x) x)
    (hg : ∀ x ∈ Icc a b, DifferentiableAt ℝ G x)
    (mono : MonotoneOn G (Icc a b)) (other : MonotoneOn (G-F) (Icc a b)) :
    posArea a b k ≤ G b-G a := by
  let V := fun x => max (k x) 0
  let I := fun x => ∫ t in a..x, V t
  have cv : ContinuousOn V (Icc a b) := hk.sup continuousOn_const
  have ci : ContinuousOn I (Icc a b) := by
    have hu := intervalIntegral.continuousOn_primitive_interval'
      (cv.intervalIntegrable_of_Icc (μ := volume) hab.le)
      (show a ∈ uIcc a b by rw [uIcc_of_le hab.le]; exact ⟨le_rfl,hab.le⟩)
    rwa [uIcc_of_le hab.le] at hu
  have di (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt I (V x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((cv.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      ((cv.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (cv.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have cg : ContinuousOn G (Icc a b) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun x => G x-I x)
    (fun x => deriv G x-V x) hab (cg.sub ci)
    (fun x hx => (hg x (Ioo_subset_Icc_self hx)).hasDerivAt.fun_sub (di x hx))
  have hx' := Icc_mem_nhds hx.1 hx.2
  have hd := (hg x (Ioo_subset_Icc_self hx)).hasDerivAt.sub (hf x hx)
  have h₁ := mono.derivWithin_nonneg (x := x)
  have h₂ := other.derivWithin_nonneg (x := x)
  rw [derivWithin_of_mem_nhds hx'] at h₁ h₂
  rw [hd.deriv] at h₂
  have h₃ : V x ≤ deriv G x := max_le (by linarith) h₁
  rw [eq_div_iff (sub_pos.mpr hab).ne',show I a=0 by simp [I] ] at he
  change I b ≤ G b-G a
  linarith only [he,mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr hab.le)]

def positiveSteps (c : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range j, max (c (i+1)-c i) 0

theorem steps_first (c : ℕ → ℝ) : Monotone (positiveSteps c) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold positiveSteps
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (le_max_right _ _)

theorem steps_second (c : ℕ → ℝ) : Monotone (positiveSteps c-c) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [Pi.sub_apply,positiveSteps,Finset.sum_range_succ]
  linarith only [le_max_left (c (i+1)-c i) 0]

theorem ratio_difference (w c d : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    ratio N w c x - ratio N w d x = ratio N w (c-d) x := by
  simp only [ratio,bernValue,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,sub_div]

theorem control_bound (hab : a < b) (hk : ContinuousOn k (Icc a b))
    (hw : Positive N w) (c : ℕ → ℝ)
    (hf : ∀ x ∈ Ioo a b,
      HasDerivAt (fun t => ratio N w c ((t-a)/(b-a))) (k x) x) :
    posArea a b k ≤ positiveSteps c N := by
  let z := fun x : ℝ => (x-a)/(b-a)
  have hp := sub_pos.mpr hab
  have hm : Monotone z := fun {_ _} he =>
    div_le_div_of_nonneg_right (by linarith only [he]) hp.le
  have hi {x : ℝ} (hx : x ∈ Icc a b) : z x ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hp.le,
      (div_le_one hp).mpr (by linarith [hx.2])⟩
  let G := fun x => ratio N w (positiveSteps c) (z x)
  let F := fun x => ratio N w c (z x)
  have hg (x : ℝ) (hx : x ∈ Icc a b) : DifferentiableAt ℝ G x :=
    (ratio_smooth hw _ (hi hx)).comp x (by unfold z; fun_prop)
  have mo : MonotoneOn G (Icc a b) :=
    fun _ hx _ hy he => ratio_mono hw (steps_first c) (hi hx) (hi hy) (hm he)
  have oth : MonotoneOn (G-F) (Icc a b) := by
    intro x hx y hy he
    change ratio N w _ (z x) - ratio N w _ (z x) ≤ ratio N w _ (z y) - ratio N w _ (z y)
    rw [ratio_difference,ratio_difference]
    exact ratio_mono hw (steps_second c) (hi hx) (hi hy) (hm he)
  have e := by_increments hab hk hf hg mo oth
  have h₀ : z a = 0 := by simp [z]
  have h₁ : z b = 1 := div_self hp.ne'
  obtain ⟨left,right⟩ := ratio_end hw (positiveSteps c)
  change posArea a b k ≤ ratio N w _ (z b) - ratio N w _ (z a) at e
  rw [h₁,h₀,left,right,show positiveSteps c 0=0 by simp [positiveSteps],sub_zero] at e
  exact e

end Whitney.Maximum.Flow
