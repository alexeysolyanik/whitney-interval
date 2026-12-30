import WhitneyLean
import WhitneyWork.IntervalWholeCost

/-! A single subdivision on either side suffices for the one-point bounds. -/
namespace Whitney.Maximum.Flow.Q.RowsInt
open Whitney.Kryakin Shift
variable {n : ℕ} {a b l u v d c y : ℚ}

def times (n : ℕ) (a b L : ℚ) :=
  get (linear (n-1) (poly (L*a) (L*b) (mainIndices n)) a b)

theorem times_eq (n : ℕ) (a b L : ℚ) : times n a b L = qTimes n a b L := by
  rw [times,get_linear,get_poly,qTimes]

def ord (n : ℕ) (a b C L : ℚ) (left : Bool) (i : ℕ) :=
  (C*coefficient n i-times n a b 1 i+(if left then times n a b L i else 0)) /
    qLinear (n-1) (coefficient (n-1)) a b i

def rise (n : ℕ) (a b C L : ℚ) (left : Bool) :=
  let v := ord n a b C L left
  total (List.range n) (fun i => max (v (i+1)-v i) 0)

def right (n : ℕ) (u d y : ℚ) :=
  let L := 1+d/u-d/n
  let C := u*(prod (mainIndices n) u-prod (mainIndices n) y)
  let r := max u (1/L)
  2*((if u < r then rise n u r C L true else 0) +
     (if r < 1 then rise n r 1 C L false else 0))

theorem right_eq (n : ℕ) (u d y : ℚ) : right n u d y = qRight n 0 u d y := by
  simp only [right,qRight,qVar,qParts,rise,qRise,ord,qOrd,times_eq]

theorem band_int (hn : 9 ≤ n) (hc : leftCost n l d u)
    (ht : tailAt n u a) (hy : tailAt n y b)
    (bounds : 0 ≤ l ∧ 0 ≤ d ∧ 0 < u ∧ u ≤ 1/4 ∧ u ≤ v ∧ u*qH n ≤ 1/4 ∧ y = u+lineH n u*l)
    (cost : right n u d y + a + b ≤ 12776/10000) : Rows n v l d := by
  rw [right_eq] at cost
  exact band hn 0 hc ht hy bounds cost

end Whitney.Maximum.Flow.Q.RowsInt
