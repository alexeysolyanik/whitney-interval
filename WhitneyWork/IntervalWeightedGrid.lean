import WhitneyLean
import WhitneyWork.IntervalCorrection

/-! The sum of the corrections for all adjacent grids, with the weight
given in Appendix B. -/
open scoped Interval
open Set MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow.TwoGrids

variable {n j i : ℕ} {f : ℝ → ℝ} {a b t : ℝ} {K : ℕ → ℝ → ℝ}

def weightFn (n j : ℕ) (t a : ℝ) :=
  (1-j/(n:ℝ))*max (a-t) 0*(1-t)^2*max (1-a) 0*(1/2+(3+1/(j:ℝ))*(1-a)^2)

theorem weightFn_ok (n j : ℕ) (t : ℝ) : Weight t (weightFn n j t) := by
  constructor
  · unfold weightFn; fun_prop
  · intro a ha
    rcases ha with h|h
    · simp [weightFn,max_eq_right (sub_nonpos.mpr h)]
    · simp [weightFn,max_eq_right (sub_nonpos.mpr h)]

theorem eval_cont (H : ZeroMeans n f) (ht : 0 < t) (ht' : t ≤ 1) (hk : Regular n t K) :
    ContinuousOn (eval n f t K) (Icc t 2) := by
  unfold eval
  refine continuousOn_finsetSum _ fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (hk i hi').mul (obs_cont H ht ht' hi')

def totalChange (n : ℕ) (t : ℝ) (i : ℕ) (u : ℝ) :=
  ∑ j ∈ Finset.Ico 1 n, change n j (weightFn n j t) i u

theorem regular_total (ht : 0 < t) (n : ℕ) : Regular n t (totalChange n t) := by
  intro i hi
  unfold totalChange
  exact continuousOn_finsetSum _ fun j hj =>
    change_reg ht (Finset.mem_Ico.mp hj).1 (weightFn_ok n j t) n i hi

theorem total_zero (H : ZeroMeans n f) (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ u in t..2, eval n f t (totalChange n t) u) = 0 := by
  have he : eval n f t (totalChange n t) =
      fun u => ∑ j ∈ Finset.Ico 1 n, eval n f t (change n j (weightFn n j t)) u := by
    funext u
    simp only [eval,totalChange,Finset.sum_mul]
    rw [Finset.sum_comm]
  have hi (j : ℕ) (hj : j ∈ Finset.Ico 1 n) :=
    (eval_cont H ht ht' (change_reg ht (Finset.mem_Ico.mp hj).1
      (weightFn_ok n j t) n)).intervalIntegrable_of_Icc (μ:=volume) (show t ≤ 2 by linarith)
  rw [he,intervalIntegral.integral_finsetSum hi]
  exact Finset.sum_eq_zero fun j hj =>
    change_zero H (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 ht ht' (weightFn_ok n j t)

def priceIntegral (n : ℕ) (a b : ℝ) (K : ℕ → ℝ → ℝ) :=
  ∑ i ∈ Finset.range (n+1), price n i * ∫ u in a..b, |K i u|

theorem integral_bound (H : Normalized n f) (ht : 0 < t) (ht' : t ≤ 1)
    (ha : t ≤ a) (he : a ≤ b) (hb : b ≤ 2) (hk : Regular n t K) :
    |∫ u in a..b, eval n f t K u| ≤ priceIntegral n a b K := by
  have hi (i : ℕ) (h : i ∈ Finset.range (n+1)) :
      IntervalIntegrable (fun u => K i u * observe n f t i u) volume a b := by
    have h' := Nat.lt_succ_iff.mp (Finset.mem_range.mp h)
    exact (((hk i h').mul (obs_cont H.toZeroMeans ht ht' h')).mono
      (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc he
  unfold eval priceIntegral
  rw [intervalIntegral.integral_finsetSum hi]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i h => ?_)
  have h' := Nat.lt_succ_iff.mp (Finset.mem_range.mp h)
  have hc := (hk i h').mono (Icc_subset_Icc ha hb)
  rw [←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs he).trans
    (intervalIntegral.integral_mono_on he (hi i h).abs
      ((hc.abs.intervalIntegrable_of_Icc he).const_mul _) ?_)
  intro u hu
  rw [abs_mul,mul_comm (price n i)]
  exact mul_le_mul_of_nonneg_left (component_bound H ht (ha.trans hu.1) h') (abs_nonneg _)

end Whitney.Maximum.Flow.TwoGrids
