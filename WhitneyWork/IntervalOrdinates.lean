import WhitneyLean
import WhitneyWork.IntervalPieces
import WhitneyWork.KryakinBernsteinOps

/-! Explicit Bernstein ordinates for the rational primitives of the two kernels. -/
open Set MeasureTheory Whitney.Kryakin
open scoped Interval
noncomputable section
namespace Whitney.Maximum.Flow

variable {n d : ℕ} {a b z t C L : ℝ}

def unity (d i : ℕ) := (d.choose i:ℝ)

theorem one_repr (d : ℕ) (z : ℝ) : bernValue d (unity d) z = 1 := by
  rw [show unity d = raisedPower d 0 by funext i; simp [unity,raisedPower] ]
  simpa using raised_power (Nat.zero_le d) z

def line (d : ℕ) (a b : ℝ) := bernLinear d (unity d) a b

theorem line_pos (ha : 0 < a) (hb : 0 < b) : Positive (d+1) (line d a b) := by
  intro i hi
  unfold line bernLinear unity
  by_cases h : i ≤ d
  · rw [ite_eq_left h]
    have he : 0 < (d.choose i:ℝ) := by exact_mod_cast Nat.choose_pos h
    apply add_pos_of_pos_of_nonneg (mul_pos ha he)
    split <;> positivity
  · have e : i = d+1 := by omega
    subst i
    simp [hb]

theorem line_repr (d : ℕ) (a b z : ℝ) :
    bernValue (d+1) (line d a b) z = a+(b-a)*z := by
  rw [line,bern_linear,one_repr]
  ring

def degreeP (n : ℕ) := (support n).card
def timesPhi (n : ℕ) (a b L : ℝ) : ℕ → ℝ :=
  bernLinear (degreeP n) (productCoeffs (L*a) (L*(b-a)) (support n).toList) a b

theorem times_repr (n : ℕ) (a b L z : ℝ) :
    bernValue (degreeP n+1) (timesPhi n a b L) z =
    (a+(b-a)*z)*phi n (L*(a+(b-a)*z)) := by
  rw [timesPhi,bern_linear,degreeP,← product_cell]
  rw [show a*(1-z)+b*z = a+(b-a)*z by ring,show L*a+L*(b-a)*z=L*(a+(b-a)*z) by ring]
  rfl

def numer (n : ℕ) (a b C L : ℝ) (left : Bool) (i : ℕ) :=
  C*unity (degreeP n+1) i - timesPhi n a b 1 i +
    (if left then timesPhi n a b L i else 0)

def ordinates (n : ℕ) (a b C L : ℝ) (left : Bool) (i : ℕ) :=
  numer n a b C L left i / line (degreeP n) a b i

theorem numer_repr (n : ℕ) (a b C L z : ℝ) (left : Bool) :
    bernValue (degreeP n+1) (numer n a b C L left) z =
      C - (a+(b-a)*z)*phi n (a+(b-a)*z) +
        (if left then (a+(b-a)*z)*phi n (L*(a+(b-a)*z)) else 0) := by
  have main := times_repr n a b 1 z
  rw [one_mul] at main
  have h := times_repr n a b L z
  have h₀ := one_repr (degreeP n+1) z
  unfold bernValue at *
  cases left <;> simp only [numer, Bool.false_eq_true, ite_true, ite_false, add_zero,
      add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, h₀, mul_one, main, h]

theorem ord_repr (ha : 0 < a) (hab : a < b) (ht : t ∈ Icc a b) (n : ℕ) (C L : ℝ)
    (left : Bool) :
    ratio (degreeP n+1) (line (degreeP n) a b) (ordinates n a b C L left)
      ((t-a)/(b-a)) = (if left then UL n C L else U n C) t := by
  let z := (t-a)/(b-a)
  have he : a+(b-a)*z=t := by
    unfold z
    rw [mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
    ring
  have hp := line_pos (d := degreeP n) ha (ha.trans hab)
  have hw : bernValue (degreeP n+1)
      (fun i => ordinates n a b C L left i * line (degreeP n) a b i) z =
      bernValue (degreeP n+1) (numer n a b C L left) z := by
    unfold bernValue
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [ordinates,div_mul_cancel₀ _ (hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).ne']
  have ht' := ha.trans_le ht.1
  unfold ratio
  rw [hw,numer_repr,line_repr,he]
  cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true,U,UL] <;> field_simp <;> ring

def riseCost (n : ℕ) (a b C L : ℝ) (left : Bool) :=
  positiveSteps (ordinates n a b C L left) (degreeP n+1)

theorem one_piece (ha : 0 < a) (hab : a < b) (n : ℕ) (C L : ℝ) (left : Bool) :
    Controls (if left then UL n C L else U n C) a b (riseCost n a b C L left) :=
  Controls.single hab (line_pos ha (ha.trans hab))
    (fun _ ht => ord_repr ha hab ht n C L left) le_rfl

end Whitney.Maximum.Flow
