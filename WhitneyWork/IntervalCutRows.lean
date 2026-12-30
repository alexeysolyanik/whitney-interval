import WhitneyLean
import WhitneyWork.IntervalQuotient

namespace Whitney.Maximum.Flow.Q.RowsInt.Trim
open Whitney.Kryakin Shift
variable {n : ℕ} {a b u c : ℚ} {e : ℕ → ℚ}

def colR (n j : ℕ) (a b : ℚ) : Row :=
  let p := removed a b (mainIndices n) j
  merge (scaleR 2 p)
    (linear (n-3) (diffR (n-3) p) (a/(b-a)) ((a+(b-a))/(b-a)))

def major (n : ℕ) (a b : ℚ) :=
  sumR (fun j => scaleR (qWeight n j) (absR (colR n j a b))) (mainIndices n)

theorem major_eq (n : ℕ) (a b : ℚ) :
    get (major n a b) = qMajor n a b := by
  funext i
  simp only [major,get_sum,get_scale,get_abs,colR,get_merge,get_linear,get_diff,removed_eq,gapIndices,
    qColumn,qMajor]

def lossCheck (n : ℕ) (a b : ℚ) (e : ℕ → ℚ) :=
  decide (e (lossDegree n+1)=0) &&
  Node.all (lossDegree n+1) (fun i =>
    decide ((b-a)*get (major n a b) i ≤ -qDiff (lossDegree n) e i))

theorem loss_sound (h : lossCheck n a b e = true) :
    Loss n a b (fun i => (e i:ℝ)) := by
  apply make_loss
  unfold lossCheck at h
  rw [major_eq] at h
  exact h

def omitted (n j : ℕ) (a b : ℚ) := removed a b (idx n) j

def slope (n : ℕ) (a b : ℚ) (i : ℕ) :=
  get (poly a b (idx n)) i -
    get (sumR (fun j => scaleR (lineH n j * alpha n j / (j:ℚ))
      (linear (n-1) (omitted n j a b) a b)) (idx n)) i

theorem slope_eq (n : ℕ) (a b : ℚ) (i : ℕ) :
    slope n a b i = qSlope n a b i := by
  simp only [slope,qSlope,get_poly,get_sum,get_scale,get_linear,omitted,removed_eq,qOmit]

def numerator (n : ℕ) (a b u : ℚ) (i : ℕ) :=
  let d := slope n (a+lineH n a*u) (b+lineH n b*u) i - slope n a b i
  (slope n 0 0 0-slope n u u 0)*coefficient n i+max (d/lineH n a) (d/lineH n b) -
    ((1-2/(n:ℚ))*u)*(coefficient n i-qLinear (n-1) (get (omitted n (middle n) a b)) 1 1 i)

def costCheck (n : ℕ) (a b u c : ℚ) (e : ℕ → ℚ) :=
  Node.all (n+1) (fun i => decide (numerator n a b u i/lineH n u +
    qLinear (lossDegree n+1) e 1 1 i ≤ (12776/10000-1-c)*coefficient n i))

theorem left_sound (hn : 9 ≤ n) (h : costCheck n a b u c e = true)
    (bounds : a < b ∧ b ≤ 1 ∧ u ≤ 1)
    (he : Loss n a b (fun i => (e i:ℝ))) (hp : Site n b c) :
    leftCost n a b u := by
  have hn' : numerator n a b u = qNumer n a b u := by
    funext i
    simp only [numerator,qNumer,qSlopeDiff,slope_eq,qPoly,omitted,qOmit,removed_eq]
  apply left_ok hn _ bounds he hp
  unfold costCheck at h
  rw [hn'] at h
  exact h

end Whitney.Maximum.Flow.Q.RowsInt.Trim

