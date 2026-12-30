import WhitneyLean
import WhitneyWork.KryakinMeans

/-! The two families of integrated differences in V7, §1. We work
with an oscillation of two, so the cap on a difference is 779/500. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

structure Signal (n : ℕ) (f : ℝ → ℝ) (T : ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 T)
  size : ∀ t ∈ Icc (0:ℝ) T, |f t| ≤ 1
  step : ∀ x h : ℝ, (∀ j : ℕ, j ≤ n → x+j*h ∈ Icc (0:ℝ) T) →
    |diff n h f x| ≤ 779/500

variable {n : ℕ} {f : ℝ → ℝ} {T a b : ℝ}

theorem Signal.change (H : Signal n f T) {c : ℝ} (hc : |c| = 1) (u v L : ℝ)
    (he : ∀ x ∈ Icc (0:ℝ) L, u*x+v ∈ Icc (0:ℝ) T) :
    Signal n (fun x => c*f (u*x+v)) L := by
  refine ⟨continuousOn_const.mul (H.cont.comp (f := fun x => u*x+v) (by fun_prop)
    (fun x hx => he x hx)),fun t ht => ?_,fun x h hx => ?_⟩
  · rw [abs_mul,hc,one_mul]
    exact H.size _ (he t ht)
  · rw [diff_const_mul,diff_comp_affine,abs_mul,hc,one_mul]
    apply H.step
    intro j hj
    convert he _ (hx j hj) using 1
    ring

theorem Signal.segment (H : Signal n f T) (ha : a ∈ Icc (0:ℝ) T)
    (hb : b ∈ Icc (0:ℝ) T) : IntervalIntegrable f volume a b :=
  (H.cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable

theorem Signal.mean_inc (H : Signal n f T) (ha : a ∈ Icc (0:ℝ) T)
    (hb : b ∈ Icc (0:ℝ) T) :
    (b-a)*lineMean f a b = prim f b - prim f a := by
  by_cases hab : b = a
  · simp [hab]
  have e := intervalIntegral.integral_add_adjacent_intervals
    (H.segment ⟨le_rfl,ha.1.trans ha.2⟩ ha) (H.segment ha hb)
  unfold lineMean ray prim
  rw [intervalIntegral.integral_comp_add_mul f (sub_ne_zero.mpr hab),
      mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul,
      mul_inv_cancel_left₀ (sub_ne_zero.mpr hab)]
  linarith

theorem Signal.incr (H : Signal n f T) (ha : a ∈ Icc (0:ℝ) T)
    (hb : b ∈ Icc (0:ℝ) T) (hle : a ≤ b) : |prim f b - prim f a| ≤ b-a := by
  have e := intervalIntegral.integral_add_adjacent_intervals
    (H.segment ⟨le_rfl,ha.1.trans ha.2⟩ ha) (H.segment ha hb)
  have he : prim f b - prim f a = ∫ t in a..b, f t := by unfold prim; linarith
  rw [he]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := a) (b := b) (C := 1) (by
      intro t ht
      rw [uIoc_of_le hle] at ht
      rw [Real.norm_eq_abs]
      exact H.size t ⟨ha.1.trans ht.1.le,ht.2.trans hb.2⟩)
  simpa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hle)] using hi

theorem ray_mem {r : ℝ} (ha : a ∈ Icc (0:ℝ) T)
    (hb : b ∈ Icc (0:ℝ) T) (hr : r ∈ Icc (0:ℝ) 1) : ray a b r ∈ Icc (0:ℝ) T := by
  unfold ray
  constructor
  · nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr hr.2),mul_nonneg hb.1 hr.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hr.2),
      mul_nonneg (sub_nonneg.mpr hb.2) hr.1]

theorem Signal.mean (H : Signal n f T) {h k : ℝ}
    (ha : ∀ j : ℕ, j ≤ n → a+j*h ∈ Icc (0:ℝ) T)
    (hb : ∀ j : ℕ, j ≤ n → b+j*k ∈ Icc (0:ℝ) T) :
    |meanDifference n f a h b k| ≤ 779/500 := by
  have hc : ∀ j ∈ Finset.range (n+1), ContinuousOn
      (fun r => (-1:ℝ)^j * (n.choose j : ℝ) * f (ray (a+j*h) (b+j*k) r)) (Icc 0 1) := by
    intro j hj
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine continuousOn_const.mul (H.cont.comp (f := ray (a+j*h) (b+j*k)) ?_ ?_)
    · unfold ray; fun_prop
    · exact fun _ hr => ray_mem (ha j hj') (hb j hj') hr
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r => diff n (ray h k r) f (ray a b r)) (a := 0) (b := 1) (C := 779/500) (by
      intro r hr
      rw [uIoc_of_le zero_le_one] at hr
      rw [Real.norm_eq_abs]
      apply H.step
      intro j hj
      rw [ray_step]
      exact ray_mem (ha j hj) (hb j hj) ⟨hr.1.le, hr.2⟩)
  simp only [diff,ray_step] at hi
  rw [intervalIntegral.integral_finsetSum
    (f := fun j r => (-1:ℝ)^j * (n.choose j : ℝ) * f (ray (a+j*h) (b+j*k) r))
    (fun j hj => ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]; exact hc j hj))] at hi
  simpa only [intervalIntegral.integral_const_mul,meanDifference,lineMean,
    Real.norm_eq_abs,sub_zero,abs_one,mul_one,one_mul] using hi

end Whitney.Maximum
