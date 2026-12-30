import WhitneyLean
import WhitneyWork.IntervalQBase

/-! A rational version of variationSum. The parameter k is one less than
the number of subdivisions on each side of the change of formula. -/
open Set Whitney.Kryakin
namespace Whitney.Maximum.Flow.Q
open Shift
variable {n : ℕ} {a b u c : ℚ}

def qTimes (n : ℕ) (a b L : ℚ) :=
  qLinear (n-1) (qProduct (L*a) (L*b-L*a) (mainIndices n)) a b

def qOrd (n : ℕ) (a b C L : ℚ) (left : Bool) (i : ℕ) :=
  (C*coefficient n i-qTimes n a b 1 i+(if left then qTimes n a b L i else 0)) /
    qLinear (n-1) (coefficient (n-1)) a b i

theorem times_cast (hn : 9 ≤ n) (a b L : ℚ) (i : ℕ) :
    (qTimes n a b L i:ℝ) = timesPhi n a b L i := by
  rw [qTimes,qLinear_cast,prod_cast _ _ (mainIndices_nodup n) (mainIndices_set n),
    timesPhi,degreeP,size_support hn]
  rw [Rat.cast_mul,Rat.cast_mul,← mul_sub]
  rfl

theorem ord_cast (hn : 9 ≤ n) (a b C L : ℚ) (left : Bool) (i : ℕ) :
    (qOrd n a b C L left i:ℝ) = ordinates n a b C L left i := by
  have he : degreeP n+1=n := by rw [degreeP,size_support hn];omega
  unfold ordinates numer line
  rw [he,show degreeP n=n-1 from size_support hn]
  cases left <;> simp only [qOrd,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    uni_cast,times_cast hn,Rat.cast_one,Rat.cast_zero,qLinear_cast,ite_true,ite_false,Bool.false_eq_true]

def qRise (n : ℕ) (a b C L : ℚ) (left : Bool) :=
  let v := qOrd n a b C L left
  total (List.range n) (fun i => max (v (i+1)-v i) 0)

theorem rise_cast (hn : 9 ≤ n) (a b C L : ℚ) (left : Bool) :
    (qRise n a b C L left:ℝ) = riseCost n a b C L left := by
  have he : degreeP n+1=n := by rw [degreeP,size_support hn];omega
  unfold qRise
  rw [total_cast _ List.nodup_range (List.toFinset_range n),riseCost,he,positiveSteps]
  simp only [Rat.cast_max,Rat.cast_sub,ord_cast hn,Rat.cast_zero]

def qParts (n : ℕ) (C L : ℚ) (left : Bool) : ℕ → ℚ → ℚ → ℚ
  | 0, a, b => if a < b then qRise n a b C L left else 0
  | k+1, a, b =>
      let t := a+(b-a)/((k:ℚ)+2)
      (if a < t then qRise n a t C L left else 0)+qParts n C L left k t b

theorem parts_cast (hn : 9 ≤ n) (C L : ℚ) (left : Bool) (k : ℕ) (a b : ℚ) :
    (qParts n C L left k a b:ℝ) = costParts n C L left k a b := by
  induction k generalizing a with
  | zero =>
    simp only [qParts,costParts,Rat.cast_lt]
    split <;> simp [rise_cast hn]
  | succ k ih =>
    rw [qParts,costParts]
    let t := a+(b-a)/((k:ℚ)+2)
    have ht : (t:ℝ) = (a:ℝ)+(b-a)/((k:ℝ)+2) := by unfold t;push_cast;rfl
    rw [←ht,Rat.cast_add,ih]
    simp only [Rat.cast_lt]
    split <;> simp [rise_cast hn,t]

def qVar (n k : ℕ) (u L C : ℚ) :=
  2*(qParts n C L true k u (max u (1/L))+qParts n C L false k (max u (1/L)) 1)

theorem var_cast (hn : 9 ≤ n) (k : ℕ) (u L C : ℚ) :
    (qVar n k u L C:ℝ) = variationSum n k u L C := by
  simp [qVar,variationSum,parts_cast hn]

end Whitney.Maximum.Flow.Q
