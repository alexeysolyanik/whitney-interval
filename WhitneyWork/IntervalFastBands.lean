import WhitneyLean
import WhitneyWork.IntervalDigits

/-! The two large comparisons use the same coefficients as the
original checks. Only the implementation of polynomial multiplication changes. -/
namespace Whitney.Maximum.Flow.Q.Digits
open Whitney.Kryakin Shift
variable {n : ℕ} {a b u c : ℚ} {e : ℕ → ℚ}

def columnFast (n j : ℕ) (a b : ℚ) (i : ℕ) :=
  let p := product a b (gapIndices n j)
  2*p i+qLinear (n-3) (qDiff (n-3) p) (a/(b-a)) ((a+(b-a))/(b-a)) i

def majorFast (n : ℕ) (a b : ℚ) (i : ℕ) :=
  total (mainIndices n) (fun j => qWeight n j * |columnFast n j a b i|)

def lossCheck (n : ℕ) (a b : ℚ) (e : ℕ → ℚ) :=
  decide (e (lossDegree n+1)=0) &&
  Node.all (lossDegree n+1) (fun i =>
    decide ((b-a)*majorFast n a b i ≤ -qDiff (lossDegree n) e i))

theorem loss_sound (h : lossCheck n a b e = true) :
    Loss n a b (fun i => (e i:ℝ)) := by
  have hm : majorFast n a b = qMajor n a b := by
    funext i
    simp only [majorFast,columnFast,qMajor,qColumn,product_eq]
  apply make_loss
  unfold lossCheck at h
  rw [hm] at h
  exact h

def omitted (n j : ℕ) (a b : ℚ) := product a b ((idx n).erase j)

def slope (n : ℕ) (a b : ℚ) (i : ℕ) :=
  product a b (idx n) i -
    total (idx n) (fun j => lineH n j * alpha n j / (j:ℚ) *
      qLinear (n-1) (omitted n j a b) a b i)

def numerator (n : ℕ) (a b u : ℚ) (i : ℕ) :=
  let d := slope n (a+lineH n a*u) (b+lineH n b*u) i - slope n a b i
  (slope n 0 0 0-slope n u u 0)*coefficient n i+max (d/lineH n a) (d/lineH n b) -
    ((1-2/(n:ℚ))*u)*(coefficient n i-qLinear (n-1) (omitted n (middle n) a b) 1 1 i)

def costCheck (n : ℕ) (a b u c : ℚ) (e : ℕ → ℚ) :=
  Node.all (n+1) (fun i => decide (numerator n a b u i/lineH n u +
    qLinear (lossDegree n+1) e 1 1 i ≤ (12776/10000-1-c)*coefficient n i))

theorem left_sound (hn : 9 ≤ n) (h : costCheck n a b u c e = true)
    (bounds : a < b ∧ b ≤ 1 ∧ u ≤ 1)
    (he : Loss n a b (fun i => (e i:ℝ))) (hp : Site n b c) :
    leftCost n a b u := by
  have hn' : numerator n a b u = qNumer n a b u := by
    funext i
    simp only [numerator,qNumer,qSlopeDiff,slope,qPoly,qSlope,omitted,qOmit,product_eq]
  apply left_ok hn _ bounds he hp
  unfold costCheck at h
  rw [hn'] at h
  exact h

end Whitney.Maximum.Flow.Q.Digits
