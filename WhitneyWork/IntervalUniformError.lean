import WhitneyLean
import WhitneyWork.IntervalSecant

/-! Uniform polynomial enclosures on [-1,1] used in Appendix C.
Division uses a residual identity, so no regularity of the error term
is needed. Integration only requires continuity of the integrand. -/
open scoped Interval
open Set MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow.TwoGrids

variable {F G : ℝ → ℝ} {e f a b c r : ℝ} {p q : ℕ → ℝ} {d : ℕ}

def encloses (F G : ℝ → ℝ) (e : ℝ) :=
  ∀ v ∈ Icc (-1:ℝ) 1, |F v-G v| ≤ e

theorem encloses.nonneg (h : encloses F G e) : 0 ≤ e :=
  (abs_nonneg _).trans (h 1 ⟨by norm_num,le_rfl⟩)

theorem power_bound (p : ℕ → ℝ) (d : ℕ) {v : ℝ} (hv : v ∈ Icc (-1:ℝ) 1) :
    |powers d p v| ≤ ∑ i ∈ Finset.range (d+1), |p i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hv))

theorem error_add {A B : ℝ → ℝ} (hf : encloses F A e) (hg : encloses G B f) (c : ℝ) :
    encloses (fun v => F v+c*G v) (fun v => A v+c*B v) (e+|c| * f) := by
  intro v hv
  rw [show (F v+c*G v)-(A v+c*B v)=F v-A v+c*(G v-B v) by ring]
  exact (abs_add_le _ _).trans (add_le_add (hf v hv) (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg v hv) (abs_nonneg _)))

theorem linear_error (hf : encloses F G e)
    (h : ∀ v ∈ Icc (-1:ℝ) 1, |(a+b*v)*G v-powers d q v| ≤ r) :
    encloses (fun v => (a+b*v)*F v) (powers d q) ((|a|+|b|)*e+r) := by
  intro v hv
  have ha := abs_le.mpr hv
  have hb : |a+b*v| ≤ |a|+|b| :=
    (abs_add_le _ _).trans (add_le_add le_rfl (by rw [abs_mul]
                                                  exact mul_le_of_le_one_right (abs_nonneg _) ha))
  have hk := mul_le_mul hb (hf v hv) (abs_nonneg _) (by positivity)
  rw [← abs_mul,mul_sub] at hk
  exact (abs_sub_le _ ((a+b*v)*G v) _).trans (add_le_add hk (h v hv))

theorem divide_error (hf : encloses F G e) (ha : 1 < a) (hc : 0 ≤ c)
    (h : ∀ v ∈ Icc (-1:ℝ) 1, |c*G v-(a+v)*powers d q v| ≤ r) :
    encloses (fun v => c*F v/(a+v)) (powers d q) ((c*e+r)/(a-1)) := by
  intro v hv
  have hp : a-1 ≤ a+v := by linarith [hv.1]
  have h₀ : 0 < a+v := (sub_pos.mpr ha).trans_le hp
  have hs : |c*F v-c*G v| ≤ c*e := by
    rw [←mul_sub,abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hf v hv) hc
  have hu := (abs_sub_le _ (c*G v) _).trans (add_le_add hs (h v hv))
  dsimp only
  rw [div_sub' h₀.ne',abs_div,abs_of_pos h₀]
  exact div_le_div₀ ((abs_nonneg _).trans hu) hu (sub_pos.mpr ha) hp

theorem residual_power (A B : ℝ → ℝ) (c : ℝ) (d : ℕ)
    (he : ∀ v : ℝ, A v - B v = c*v^d) : encloses A B |c| := by
  intro v hv
  rw [he,abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hv))

theorem integrated_error (hf : encloses F G e) (hc : ContinuousOn F (Icc (-1:ℝ) 1))
    (hg : ContinuousOn G (Icc (-1:ℝ) 1)) :
    encloses (fun v => ∫ s in (-1:ℝ)..v, F s) (fun v => ∫ s in (-1:ℝ)..v, G s) (2*e) := by
  intro v hv
  have hi := (hc.mono (Icc_subset_Icc_right hv.2)).intervalIntegrable_of_Icc (μ:=volume) hv.1
  have hj := (hg.mono (Icc_subset_Icc_right hv.2)).intervalIntegrable_of_Icc (μ:=volume) hv.1
  rw [←intervalIntegral.integral_sub hi hj]
  refine (intervalIntegral.abs_integral_le_integral_abs hv.1).trans ?_
  have h := intervalIntegral.integral_mono_on hv.1 (hi.sub hj).abs
    (intervalIntegrable_const (μ:=volume) (c:=e)) (fun s hs => hf s ⟨hs.1,hs.2.trans hv.2⟩)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [hv.2]) hf.nonneg)

end Whitney.Maximum.Flow.TwoGrids
