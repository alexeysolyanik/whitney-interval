import WhitneyLean
import WhitneyWork.IntervalTransform

open scoped Interval
open Set MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow.TwoGrids

variable {a b c d t : ℝ} {w : ℝ → ℝ} {k g : ℕ → ℝ → ℝ} {s : Finset ℕ}

theorem finite_transform (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 < c) (he : c ≤ d) (hd : d ≤ 2*c)
    (hw : Weight t w) (hk : ∀ i ∈ s, ContinuousOn (k i) (Icc c d))
    (hg : ∀ i ∈ s, ContinuousOn (g i) (Icc t 2)) :
    (∫ a in t..1, w a/a * ∫ r in c..d, ∑ i ∈ s, k i r * g i (r/c*a)) =
      ∫ u in t..2, ∑ i ∈ s, transform w (k i) c d u * g i u := by
  have h₁ (i : ℕ) (hi : i ∈ s) := box₁ ht hc hd (hk i hi) (hg i hi)
  have hc₁ (i : ℕ) (hi : i ∈ s) :
      ContinuousOn (fun a => w a/a * ∫ r in c..d, k i r*g i (r/c*a)) (Icc t 1) := by
    refine ContinuousOn.mul ?_ (integrate he (h₁ i hi))
    exact hw.cont.continuousOn.div continuousOn_id (fun _ hx => (ht.trans_le hx.1).ne')
  have hc₂ (i : ℕ) (hi : i ∈ s) :
      ContinuousOn (fun u => transform w (k i) c d u * g i u) (Icc t 2) :=
    (transform_cont ht hc he hw (hk i hi)).mul (hg i hi)
  calc
    _ = ∫ a in t..1, ∑ i ∈ s, w a/a * ∫ r in c..d, k i r*g i (r/c*a) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht']
      intro a ha
      dsimp only
      rw [intervalIntegral.integral_finsetSum
        (f:=fun i r => k i r * g i (r/c*a))
        (fun i hi => (left_section (h₁ i hi) ha).intervalIntegrable_of_Icc he),Finset.mul_sum]
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum
          (fun i hi => (hc₁ i hi).intervalIntegrable_of_Icc (μ:=volume) ht'),
        intervalIntegral.integral_finsetSum
          (fun i hi => (hc₂ i hi).intervalIntegrable_of_Icc (μ:=volume) (show t ≤ 2 by linarith))]
      exact Finset.sum_congr rfl fun i hi => transform_eq ht ht' hc he hd hw (hk i hi) (hg i hi)

variable {n j : ℕ} {f : ℝ → ℝ}
def observe (n : ℕ) (f : ℝ → ℝ) (t : ℝ) (i : ℕ) (u : ℝ) := component n f i (t/u)
def averaged (n j : ℕ) (f : ℝ → ℝ) (t a : ℝ) :=
  ∫ r in (j:ℝ)..((j+1:ℕ):ℝ),
    ∑ i ∈ Finset.range (n+1), channel n j i r * observe n f t i (r/j*a)

theorem at_step (H : ZeroMeans n f) (hj : 0 < j) (hn : j < n)
    (ht : 0 < t) (ht' : t ≤ a) :
    averaged n j f t a =
      observe n f t j a / coeff n j -
      observe n f t (j+1) ((((j+1:ℕ):ℝ)/j)*a) / coeff n (j+1) := by
  have hp := ht.trans_le ht'
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  let z := j*t/a
  have hz : 0 < z := by unfold z; positivity
  have hu : z ≤ j := (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left ht' hj'.le)
  have eq := identity H hn hz hu
  have he (r : ℝ) (hr : 0 < r) : z/r = t/(r/j*a) := by unfold z; field_simp
  have e₀ : z/j=t/a := by rw [he _ hj',div_self hj'.ne',one_mul]
  have e₁ := he (↑(j+1:ℕ)) (by positivity)
  have h₀ : row n f (z/j) j = observe n f t j a := by
    simp only [observe,component,e₀,ite_eq_right hj.ne']
  have h₁ : row n f (z/(j+1:ℕ)) (j+1) = observe n f t (j+1) ((((j+1:ℕ):ℝ)/j)*a) := by
    simp only [observe,component,e₁,ite_eq_right (Nat.succ_ne_zero j)]
  have heq : averaged n j f t a =
      ∫ r in (j:ℝ)..((j+1:ℕ):ℝ), density n j f z r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show (j:ℝ) ≤ ((j+1:ℕ):ℝ) by simp)]
    intro r hr
    simp only [density_eq,observe,he r (hj'.trans_le hr.1)]
  rw [← heq,h₀,h₁] at eq
  linarith only [eq]

end Whitney.Maximum.Flow.TwoGrids
