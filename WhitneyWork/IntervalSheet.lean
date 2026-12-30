import WhitneyLean
import WhitneyWork.IntervalSecant
import WhitneyWork.IntervalQBand

/-! The finite numerical arguments of the remaining comparison.
The two tests have no function of the approximation problem as input. -/
open Set Whitney.Kryakin
namespace Whitney.Maximum.Flow.Fixed

structure Input where
  x : ℚ
  p : ℚ
  r : ℚ

structure Knot where
  x : ℚ
  p : ℚ
  r : ℚ
  t : ℚ

structure Strip where
  d : ℚ
  y : ℚ
  bound : ℚ
  k : ℕ

structure Sheet where
  u : ℚ
  v : ℚ
  start : ℚ
  atU : ℚ
  atV : ℚ
  inputs : List Input
  knots : List Knot
  strips : List Strip

def Enclosures (n : ℕ) (I : List Input) :=
  ∀ q ∈ I, TwoGrids.cost n true q.x ≤ phi n q.x+q.p ∧ TwoGrids.cost n false q.x ≤ q.r

def stepLoss (n : ℕ) (x y : ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 =>
    let i := lossDegree n-k
    ((y-x)*Q.qMajor n x y i+((i:ℚ)+1)*stepLoss n x y k)/((k:ℚ)+1)

def losses (n : ℕ) (x y : ℚ) (i : ℕ) := stepLoss n x y (lossDegree n+1-i)

def leftCheck (n : ℕ) (u : ℚ) (a b : Knot) :=
  let e := losses n a.x b.x
  decide (a.x < b.x ∧ b.x ≤ 1 ∧ u ≤ 1) &&
    Q.goodLoss n a.x b.x e && Q.checkNear n a.x b.x u b.p e

def stepCheck (n : ℕ) (I : List Input) (a b : Knot) :=
  let h := losses n a.x b.x 0
  decide (0 < a.x ∧ a.x < b.x ∧ b.x ≤ 1 ∧ b.r+h ≤ a.t ∧ b.t ≤ a.t) &&
  (decide (b.r+h ≤ a.r) || I.any fun q => decide (q.x=a.x ∧ q.r=a.r)) &&
  (decide (b.p+h ≤ a.p ∨ a.r=a.p) || I.any fun q => decide (q.x=a.x ∧ q.p=a.p))

def walk (n : ℕ) (I : List Input) (u : ℚ) : Knot → List Knot → Bool
  | _, [] => false
  | b, a::as => leftCheck n u a b &&
      (if as.isEmpty then decide (a.x=0) else stepCheck n I a b && walk n I u a as)

def contains (L : List Knot) (x c : ℚ) :=
  L.any (fun a => decide (a.x=x ∧ a.t=c ∧ 0 < a.x))

def stripCheck (n : ℕ) (s : Sheet) (l : ℚ) (d : Strip) :=
  decide (0 ≤ l ∧ 0 ≤ d.d ∧ d.d ≤ 1 ∧ 0 < s.u ∧ s.u ≤ 1/4 ∧ s.u ≤ s.v ∧
    s.u*Q.qH n ≤ 1/4 ∧ d.y=s.u+Q.lineH n s.u*l) &&
    contains s.knots d.y d.bound &&
    decide (Q.qRight n d.k s.u d.d d.y + s.atU + d.bound ≤ 12776/10000)

def cover (n : ℕ) (s : Sheet) : ℚ → List Strip → Bool
  | _, [] => false
  | l, d::ds => stripCheck n s l d &&
      (if ds.isEmpty then decide (d.d=1) else cover n s d.d ds)

def test (n : ℕ) (s : Sheet) :=
  decide (Q.alpha n 1 / (n:ℚ) ≤ s.start) &&
    walk n s.inputs s.u ⟨1,s.start,s.start,s.start⟩ s.knots &&
    contains s.knots s.u s.atU && contains s.knots s.v s.atV &&
    cover n s 0 s.strips &&
    decide (0 < s.v ∧ s.v ≤ 1/2 ∧ s.v*Q.qPole n s.v ≤ 1 ∧
      2*Q.prod (mainIndices n) s.v+2*s.atV ≤ 12776/10000)

end Whitney.Maximum.Flow.Fixed
