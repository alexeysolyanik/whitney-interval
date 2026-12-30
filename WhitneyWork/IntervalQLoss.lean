import WhitneyLean
import WhitneyWork.IntervalQVariation

/-! A rational coefficient test for the derivative of the backward integral. -/
open Set Whitney.Kryakin
namespace Whitney.Maximum.Flow.Q
open Shift
variable {n : ℕ} {a b u c : ℚ} {e : ℕ → ℚ}

def qColumn (n j : ℕ) (a b : ℚ) (i : ℕ) :=
  let p := qProduct a (b-a) (gapIndices n j)
  2*p i+qLinear (n-3) (qDiff (n-3) p) (a/(b-a)) ((a+(b-a))/(b-a)) i

theorem col_cast (n j : ℕ) (a b : ℚ) (i : ℕ) :
    (qColumn n j a b i:ℝ) = column n j a b i := by
  have he := prod_cast a b (gapIndices_nodup n j) (gapIndices_set n j)
  have he' := congrFun he i
  simp only [qColumn,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,qLinear_cast,
    qDiff_cast,he,he',Rat.cast_div,Rat.cast_sub,column,sides,bernGap,sub_zero]

def qMajor (n : ℕ) (a b : ℚ) (i : ℕ) :=
  total (mainIndices n) (fun j => qWeight n j * |qColumn n j a b i|)

theorem major_cast (n : ℕ) (a b : ℚ) (i : ℕ) :
    (qMajor n a b i:ℝ) = majorantCoeffs n a b i := by
  rw [qMajor,total_cast _ (mainIndices_nodup n) (mainIndices_set n)]
  simp [majorantCoeffs,support,qWeight_cast,col_cast]

def goodLoss (n : ℕ) (a b : ℚ) (e : ℕ → ℚ) :=
  decide (e (lossDegree n+1)=0) &&
  Node.all (lossDegree n+1) (fun i =>
    decide ((b-a)*qMajor n a b i ≤ -qDiff (lossDegree n) e i))

theorem make_loss (h : goodLoss n a b e = true) :
    Loss n a b (fun i => (e i:ℝ)) := by
  rw [goodLoss,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨by simp [h.1],fun i hi => ?_⟩
  have he := of_decide_eq_true (Node.all_spec h.2 i (Nat.lt_succ_of_le hi))
  have hr := Rat.cast_le (K:=ℝ) |>.mpr he
  rw [Rat.cast_mul,Rat.cast_sub,major_cast,Rat.cast_neg,qDiff_cast] at hr
  exact hr

theorem qleft (e : ℕ → ℚ) (n : ℕ) (a b : ℚ) :
    curve n a b (fun i => (e i:ℝ)) a = (e 0:ℝ) := by
  simp only [curve,localZ,sub_self,zero_div,bernValue]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [zero_pow hi]
  · simp

theorem qInitial (hn : 9 ≤ n) {c : ℚ} (h : alpha n 1 / (n:ℚ) ≤ c) :
    RSite n 1 (c:ℝ) := by
  have hp := Rat.cast_le (K:=ℝ) |>.mpr h
  rw [Rat.cast_div,alpha_cast,Rat.cast_natCast] at hp
  exact fun g H => ((initial (by omega : 3 ≤ n)) _ H).trans hp

end Whitney.Maximum.Flow.Q
