import WhitneyLean
import WhitneyWork.IntervalDensity

/-! Finite bounds for the 64 subintervals of one interval of length one. -/
namespace Whitney.Maximum.Flow.Node

def errAt (w j : ℕ) := (w >>> (64*j)) % 18446744073709551616

def errSum (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => errSum w j + errAt w j

def validStrip (n k W h M w : ℕ) :=
  all 64 (fun j => goodError n k W M (64*h+j) (errAt w j))

def okAll (n k W : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | h, (M,w)::t => validStrip n k W h M w && okAll n k W (h+1) t

def errorAll : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,w)::t => errSum w 64 + errorAll t

def errors (n k W E : ℕ) (rows : List (ℕ × ℕ)) :=
  okAll n k W k rows && decide (errorAll rows ≤ E)

end Whitney.Maximum.Flow.Node
