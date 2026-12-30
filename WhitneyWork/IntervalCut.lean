import WhitneyLean
import WhitneyWork.IntervalMass

/-! The two pieces of the positive integral meet at the reciprocal
dilation. If that point precedes the interval, only the second
integral is needed. -/
open scoped Interval
open Set MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

variable {n : ℕ} {a b c s L r A B x u : ℝ} {k f : ℝ → ℝ}

theorem area_plus (hk : ContinuousOn k (Icc u 1)) (hu : u ≤ a) (ha : a ≤ b)
    (hb : b ≤ c) (hc : c ≤ 1) :
    posArea a c k = posArea a b k + posArea b c k := by
  have he : ContinuousOn (fun r => max (k r) 0) (Icc u 1) := hk.sup continuousOn_const
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((he.mono (Icc_subset_Icc hu (hb.trans hc))).intervalIntegrable_of_Icc ha)
    ((he.mono (Icc_subset_Icc (hu.trans ha) hc)).intervalIntegrable_of_Icc hb)).symm

theorem area_mono (hk : ContinuousOn k (Icc u 1)) (hf : ContinuousOn f (Icc u 1))
    (hu : u ≤ a) (ha : a ≤ b) (hb : b ≤ 1)
    (he : ∀ t ∈ Icc a b, max (k t) 0 ≤ max (f t) 0) :
    posArea a b k ≤ posArea a b f :=
  intervalIntegral.integral_mono_on ha
    (((hk.sup continuousOn_const).mono (Icc_subset_Icc hu hb)).intervalIntegrable_of_Icc ha)
    (((hf.sup continuousOn_const).mono (Icc_subset_Icc hu hb)).intervalIntegrable_of_Icc ha) he

theorem area_extend (hk : ContinuousOn k (Icc u 1)) (hu : u ≤ a) (ha : a ≤ b)
    (hb : b ≤ c) (hc : c ≤ 1) :
    posArea b c k ≤ posArea a c k := by
  rw [area_plus hk hu ha hb hc]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ha (fun _ _ => le_max_right _ _))

def cutVariation (n : ℕ) (u L C : ℝ) :=
  2*(posArea u (max u (1/L)) (small n C L)+posArea (max u (1/L)) 1 (big n C))

theorem area_compare (hn : 9 ≤ n) (hu : 0 < u) (hx : u ≤ x) (hs : 1 ≤ s)
    (he : x ≤ 1/s) (hl : s ≤ L) (ha : 0 ≤ A) (hab : A ≤ B) :
    variation n x s B ≤ cutVariation n u L A := by
  have sp : 0 < s := by linarith
  have lp : 0 < L := by linarith
  have h₀ : 1/L ≤ 1/s := one_div_le_one_div_of_le sp hl
  have h₁ : 1/s ≤ 1 := (div_le_one sp).mpr hs
  have h₂ : x ≤ 1 := he.trans h₁
  have bcont (C : ℝ) : ContinuousOn (big n C) (Icc u 1) :=
    (psi_cont n).continuousOn.sub (shift_cont C hu)
  have scont (C m : ℝ) : ContinuousOn (small n C m) (Icc u 1) :=
    (bcont C).sub (continuous_const.mul
      ((psi_cont n).comp (continuous_const.mul continuous_id))).continuousOn
  let z := max x (1/L)
  have hz : x ≤ z := le_max_left _ _
  have z₁ : z ≤ 1/s := max_le he h₀
  have z₂ : z ≤ 1 := z₁.trans h₁
  have z₃ := hx.trans hz
  have left : posArea x z (small n B s) ≤ posArea u (max u (1/L)) (small n A L) := by
    rcases le_total x (1/L) with h|h
    · rw [show z = 1/L by exact max_eq_right h,max_eq_right (hx.trans h)]
      refine le_trans (area_mono (scont B s) (scont A L) hx h (h₀.trans h₁) ?_)
        (area_extend (scont A L) le_rfl hx h (h₀.trans h₁))
      intro r hr
      exact small_to_small hn (hu.trans_le (hx.trans hr.1)) ha hab hs hl
        (by rw [mul_comm];exact (le_div_iff₀ lp).mp hr.2)
    · rw [show z=x by exact max_eq_left h]
      simp only [posArea,intervalIntegral.integral_same]
      exact intervalIntegral.integral_nonneg (le_max_left _ _) (fun _ _ => le_max_right _ _)
  have mid : posArea z (1/s) (small n B s) ≤ posArea z (1/s) (big n A) := by
    apply area_mono (scont B s) (bcont A) z₃ z₁ h₁
    intro r hr
    exact small_to_big n hab sp.le (by rw [mul_comm];exact (le_div_iff₀ sp).mp hr.2)
  have right : posArea (1/s) 1 (big n B) ≤ posArea (1/s) 1 (big n A) := by
    apply area_mono (bcont B) (bcont A) (hx.trans he) h₁ le_rfl
    intro r _
    exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right hab (sq_nonneg r)) _) le_rfl
  have last := area_extend (bcont A) (le_max_left _ (1/L)) (max_le_max hx le_rfl) z₂ le_rfl
  rw [area_plus (bcont A) z₃ z₁ h₁ le_rfl] at last
  unfold variation cutVariation
  rw [area_plus (scont B s) hx hz z₁ h₁]
  linarith only [left,mid,right,last]

end Whitney.Maximum.Flow
