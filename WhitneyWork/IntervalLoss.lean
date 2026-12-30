import WhitneyLean
import WhitneyWork.IntervalMajorant

/-! A polynomial whose negative derivative dominates the propagation cost. -/
open Set MeasureTheory Whitney.Kryakin
open scoped Interval
noncomputable section
namespace Whitney.Maximum.Flow

variable {n d : ℕ} {a b t z r : ℝ} {e : ℕ → ℝ}

def lossDegree (n : ℕ) := n-3+1

structure Loss (n : ℕ) (a b : ℝ) (e : ℕ → ℝ) : Prop where
  end_zero : e (lossDegree n+1) = 0
  deriv : ∀ i ≤ lossDegree n, (b-a)*majorantCoeffs n a b i ≤ -bernDiff (lossDegree n) e i

def localZ (a b t : ℝ) := (t-a)/(b-a)
def curve (n : ℕ) (a b : ℝ) (e : ℕ → ℝ) (t : ℝ) :=
  bernValue (lossDegree n+1) e (localZ a b t)

theorem localZ_mem (hab : a < b) (ht : t ∈ Icc a b) :
    localZ a b t ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).mpr (by linarith [ht.2])⟩

theorem localZ_eq (hab : a < b) (t : ℝ) : a+(b-a)*localZ a b t=t := by
  rw [localZ,mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
  ring

theorem last_value (d : ℕ) (p : ℕ → ℝ) : bernValue d p 1 = p d := by
  rw [bernValue,Finset.sum_eq_single d]
  · simp
  · intro i hi h
    have hh := Finset.mem_range.mp hi
    simp [zero_pow (show d-i ≠ 0 by omega)]
  · simp

theorem scaled_value (d : ℕ) (p : ℕ → ℝ) (c z : ℝ) :
    bernValue d (fun i => c * p i) z = c * bernValue d p z := by
  simp only [bernValue,Finset.mul_sum,mul_assoc]

theorem Loss.density (he : Loss n a b e) (hn : 9 ≤ n) (hab : a < b) (ht : t ∈ Icc a b) :
    majorant n t ≤ -bernValue (lossDegree n) (bernDiff (lossDegree n) e) (localZ a b t) /
      (b-a) := by
  have hz := localZ_mem hab ht
  have hu := majorant_upper hn hab hz
  rw [localZ_eq hab] at hu
  have hc := order_bern (q := fun i => (-1:ℝ)*bernDiff (lossDegree n) e i)
    (p := fun i => (b-a)*majorantCoeffs n a b i) (d := lossDegree n)
    (fun i hi => by rw [neg_one_mul]; exact he.deriv i hi) hz
  rw [scaled_value,scaled_value,neg_one_mul] at hc
  refine hu.trans ((le_div_iff₀ (sub_pos.mpr hab)).mpr ?_)
  rw [mul_comm]
  exact hc

theorem Loss.bound (he : Loss n a b e) (hn : 9 ≤ n) (hab : a < b) (ht : t ∈ Icc a b) :
    (∫ y in t..b, majorant n y) ≤ curve n a b e t := by
  let d := lossDegree n
  let F := fun x => -curve n a b e x
  let k := fun x => -bernValue d (bernDiff d e) (localZ a b x)/(b-a)
  have hc : Continuous k :=
    (((bern_cont d _).comp (show Continuous (localZ a b) by unfold localZ; fun_prop)).neg).div_const _
  have hd (x : ℝ) : HasDerivAt F (k x) x := by
    have hx : HasDerivAt (localZ a b) (1/(b-a)) x :=
      ((hasDerivAt_id' x).sub_const a).div_const _
    have h := ((bern_deriv d e (localZ a b x)).comp x hx).neg
    convert h using 1
    · rfl
    unfold k
    ring
  have hb : F b=0 := by
    unfold F curve localZ
    rw [div_self (sub_pos.mpr hab).ne',last_value,he.end_zero,neg_zero]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hc.intervalIntegrable t b)
  rw [hb,zero_sub,show -F t=curve n a b e t from neg_neg _] at hi
  rw [← hi]
  exact intervalIntegral.integral_mono_on ht.2 ((majorant_cont n).intervalIntegrable _ _)
    (hc.intervalIntegrable t b) (fun _ hx => he.density hn hab ⟨ht.1.trans hx.1,hx.2⟩)

theorem Loss.site (he : Loss n a b e) (hn : 9 ≤ n) (hab : a < b) (hb : b ≤ 1)
    (hs : Site n b r) (ht : t ∈ Icc a b) (hp : 0 < t) :
    Site n t (r+curve n a b e t) := by
  intro f h
  exact (propagate hp ht.2 hb hs _ h).trans (by linarith only [he.bound hn hab ht])

theorem Loss.tail (he : Loss n a b e) (hn : 9 ≤ n) (hab : a < b) (hb : b ≤ 1)
    (hs : RSite n b r) (ht : t ∈ Icc a b) (hp : 0 < t) :
    RSite n t (r+curve n a b e t) := by
  intro f h
  exact (propagate_remainder hp ht.2 hb hs _ h).trans (by linarith only [he.bound hn hab ht])

end Whitney.Maximum.Flow
