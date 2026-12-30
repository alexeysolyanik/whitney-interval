import WhitneyLean
import WhitneyWork.IntervalSecondIdentity

/-! Appendix B, the coefficient vector. Our scalar densities include
the factor 1/r in the measure. -/
open scoped Interval
open Set MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow.TwoGrids

variable {n i j : ℕ} {f : ℝ → ℝ} {a b z r : ℝ}

def component (n : ℕ) (f : ℝ → ℝ) (i : ℕ) (s : ℝ) :=
  if i = 0 then diff n s f 0 else row n f s i

def base (n i : ℕ) (r : ℝ) :=
  if i = 0 then -psi n r else slope n i * pointKernel n i r

def channel (n j i : ℕ) (r : ℝ) :=
  if atMiddle n j then -(1/r^2)*((i:ℝ)*tangent n r i) else base n i r

theorem base_cont (n i : ℕ) : Continuous (base n i) := by
  unfold base
  by_cases h : i = 0
  · simp only [ite_eq_left h]
    exact (psi_cont n).neg
  · simp only [ite_eq_right h]
    exact continuous_const.mul (pointKernel_cont n i)

theorem channel_cont (ha : 0 < a) (n j i : ℕ) :
    ContinuousOn (channel n j i) (Icc a b) := by
  unfold channel
  by_cases h : atMiddle n j
  · simp only [ite_eq_left h]
    refine ContinuousOn.mul ?_ (continuousOn_const.mul (tangent_cont n i).continuousOn)
    refine ContinuousOn.neg (ContinuousOn.div continuousOn_const (continuousOn_id.pow 2) ?_)
    exact fun _ hx => pow_ne_zero 2 (ha.trans_le hx.1).ne'
  · simp only [ite_eq_right h]
    exact (base_cont n i).continuousOn

theorem component_cont (H : ZeroMeans n f) (hz : 0 < z) (ha : z ≤ a) (hb : a ≤ b)
    (hi : i ≤ n) : ContinuousOn (fun u => component n f i (z/u)) (Icc a b) := by
  by_cases h : i = 0
  · simp only [component,ite_eq_left h]
    exact rescale (p:=fun s => diff n s f 0) hz ha hb (fun _ ht => H.diff_cont ht)
  · simp only [component,ite_eq_right h]
    exact av_cont H hz ha hb hi

theorem base_eq (n : ℕ) (f : ℝ → ℝ) (z r : ℝ) :
    corrected n f z r =
      ∑ i ∈ Finset.range (n+1), base n i r * component n f i (z/r) := by
  rw [split_indices,corrected,remainderSum,kernelTerm]
  have hs : (∑ i ∈ indices n, base n i r * component n f i (z/r)) =
      ∑ i ∈ indices n, slope n i * (pointKernel n i r * row n f (z/r) i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := (mem_indices.mp hi).1.ne'
    simp [base,component,h,mul_assoc]
  rw [hs]
  simp [base,component]
  ring

theorem density_eq (n j : ℕ) (f : ℝ → ℝ) (z r : ℝ) :
    density n j f z r =
      ∑ i ∈ Finset.range (n+1), channel n j i r * component n f i (z/r) := by
  by_cases h : atMiddle n j
  · simp only [density,channel,ite_eq_left h,weightedRow,pairing,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hi : i=0
    · simp [hi]
    · simp only [component,ite_eq_right hi]
      ring
  · simp only [density,channel,ite_eq_right h,base_eq]

def price (n i : ℕ) : ℝ := if i=0 then 1 else Kryakin.alpha n i

theorem component_bound (H : Normalized n f) (hz : 0 < z) (hu : z ≤ r) (hi : i ≤ n) :
    |component n f i (z/r)| ≤ price n i := by
  have hp := hz.trans_le hu
  have hs := div_pos hz hp
  have hs' := (div_le_one hp).mpr hu
  by_cases he : i=0
  · subst i
    simp only [component,ite_true]
    simp only [price,ite_true]
    exact H.step_zero hs.le hs'
  · simp only [component,ite_eq_right he]
    simp only [price,ite_eq_right he]
    exact H.fixed_alpha (origin_fits hs hs' hi)

end Whitney.Maximum.Flow.TwoGrids
