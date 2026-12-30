import WhitneyLean
import WhitneyWork.IntervalVariation

/-! Piecewise rational controls for both halves of the integral J. -/
open Set MeasureTheory Whitney.Kryakin
open scoped Interval
noncomputable section
namespace Whitney.Maximum.Flow

variable {n : ℕ} {u a b x y t L C s d r : ℝ} {F k : ℝ → ℝ}

inductive Controls (F : ℝ → ℝ) : ℝ → ℝ → ℝ → Prop
  | point {a d : ℝ} (hd : 0 ≤ d) : Controls F a a d
  | single {a b d : ℝ} {N : ℕ} {w c : ℕ → ℝ} (hab : a < b) (hw : Positive N w)
      (repr : ∀ t ∈ Icc a b, ratio N w c ((t-a)/(b-a)) = F t)
      (bound : positiveSteps c N ≤ d) : Controls F a b d
  | join {a b x y t d : ℝ} (h : a ≤ t) (h' : t ≤ b)
      (left : Controls F a t x) (right : Controls F t b y)
      (hd : x+y ≤ d) : Controls F a b d

theorem Controls.sound (H : Controls F a b d) (hk : ContinuousOn k (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt F (k x) x) :
    posArea a b k ≤ d := by
  induction H with
  | point hd => simpa [posArea] using hd
  | @single a b d N w c hab hw repr bound =>
    refine (control_bound hab hk hw c ?_).trans bound
    intro x hx
    exact (hf x hx).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2) (fun _ h => repr _ h))
  | @join a b x y t d h h' _ _ hd ih ih' =>
    have h₀ := hk.mono (Icc_subset_Icc_right h')
    have h₁ := hk.mono (Icc_subset_Icc_left h)
    have h₂ := ih h₀ (fun _ hz => hf _ ⟨hz.1,hz.2.trans_le h'⟩)
    have h₃ := ih' h₁ (fun _ hz => hf _ ⟨h.trans_lt hz.1,hz.2⟩)
    have e : posArea a b k = posArea a t k + posArea t b k :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((h₀.sup continuousOn_const).intervalIntegrable_of_Icc h)
        ((h₁.sup continuousOn_const).intervalIntegrable_of_Icc h')).symm
    rw [e]
    exact (add_le_add h₂ h₃).trans hd

def U (n : ℕ) (C r : ℝ) := -phi n r+C/r
def UL (n : ℕ) (C L r : ℝ) := U n C r+phi n (L*r)

theorem U_deriv (n : ℕ) (C : ℝ) (hr : 0 < r) :
    HasDerivAt (U n C) (big n C r) r := by
  have he := ((phi_deriv n r).neg).fun_add
    ((hasDerivAt_const r C).div (hasDerivAt_id' r) hr.ne')
  convert he using 1
  · rfl
  unfold big shift
  ring

theorem UL_deriv (n : ℕ) (C L : ℝ) (hr : 0 < r) :
    HasDerivAt (UL n C L) (small n C L r) r := by
  have he := (U_deriv n C hr).fun_add
    ((phi_deriv n (L*r)).comp r ((hasDerivAt_id' r).const_mul L))
  convert he using 1
  · rfl
  unfold small
  ring

theorem cut_control (hu : 0 < u) (hv : u ≤ 1) (hl : 1 ≤ L)
    (left : Controls (UL n C L) u (max u (1/L)) a)
    (right : Controls (U n C) (max u (1/L)) 1 b) :
    cutVariation n u L C ≤ 2*(a+b) := by
  have he := le_max_left u (1/L)
  have hc : ContinuousOn (big n C) (Icc u 1) :=
    (psi_cont n).continuousOn.sub (shift_cont C hu)
  have hh : ContinuousOn (small n C L) (Icc u 1) :=
    hc.sub (continuous_const.mul
      ((psi_cont n).comp (continuous_const.mul continuous_id))).continuousOn
  have hp := max_le hv ((div_le_one (by linarith : 0 < L)).mpr hl)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (left.sound (hh.mono (Icc_subset_Icc_right hp))
      (fun r hr => UL_deriv n C L (hu.trans hr.1)))
    (right.sound (hc.mono (Icc_subset_Icc_left he))
      (fun r hr => U_deriv n C ((hu.trans_le he).trans hr.1)))) (by norm_num)

end Whitney.Maximum.Flow
