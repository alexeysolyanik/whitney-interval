import WhitneyLean
import WhitneyWork.IntervalQLoss

open Set Whitney.Kryakin
namespace Whitney.Maximum.Flow.Q
open Shift
variable {n : ℕ} {a b u c : ℚ} {e : ℕ → ℚ}

def qOmit (n j : ℕ) (a b : ℚ) := qProduct a (b-a) ((idx n).erase j)

theorem omit_cast (n j : ℕ) (a b : ℚ) :
    (fun i => (qOmit n j a b i:ℝ)) = omitCoeffs n j a b :=
  prod_cast a b ((idx_clean n).erase j) (sub_set n j)

def qSlope (n : ℕ) (a b : ℚ) (i : ℕ) :=
  qProduct a (b-a) (idx n) i -
    total (idx n) (fun j => lineH n j * alpha n j / (j:ℚ) *
      qLinear (n-1) (qOmit n j a b) a b i)

theorem slope_cast (n : ℕ) (a b : ℚ) (i : ℕ) :
    (qSlope n a b i:ℝ) = slopeCoeffs n a b i := by
  rw [qSlope,Rat.cast_sub,total_cast _ (idx_clean n) (idx_set n)]
  have he := congrFun (prod_cast a b (idx_clean n) (idx_set n)) i
  simp only [Rat.cast_mul,Rat.cast_div,h_cast,alpha_cast,Rat.cast_natCast,qLinear_cast,
    omit_cast,he,slopeCoeffs,budget,fullCoeffs,numeratorCol]

def qPoly (n : ℕ) (a : ℚ) := qSlope n a a 0

theorem poly_cast (hn : 9 ≤ n) (a : ℚ) : (qPoly n a:ℝ) = slopePoly n a := by
  rw [qPoly,slope_cast]
  have h := slope_repr hn a a 0
  simp only [mul_zero,add_zero,bernValue] at h
  rw [Finset.sum_eq_single 0] at h
  · simpa using h
  · intro i _ hi
    simp [zero_pow hi]
  · simp

def qSlopeDiff (n : ℕ) (a b u : ℚ) (i : ℕ) :=
  qSlope n (a+lineH n a*u) (b+lineH n b*u) i - qSlope n a b i

def qNumer (n : ℕ) (a b u : ℚ) (i : ℕ) :=
  let d := qSlopeDiff n a b u i
  (qPoly n 0-qPoly n u)*coefficient n i+max (d/lineH n a) (d/lineH n b) -
    ((1-2/(n:ℚ))*u)*(coefficient n i-qLinear (n-1) (qOmit n (middle n) a b) 1 1 i)

theorem numer_cast (hn : 9 ≤ n) (a b u : ℚ) (i : ℕ) :
    (qNumer n a b u i:ℝ) = numerCoeffs n a b u i := by
  simp only [qNumer,qSlopeDiff,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,
    Rat.cast_max,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast,poly_cast hn,
    slope_cast,h_cast,uni_cast,qLinear_cast,omit_cast,numerCoeffs,quotientCoeffs,diffSlope,liftedPhi]

def checkNear (n : ℕ) (a b u c : ℚ) (e : ℕ → ℚ) :=
  Node.all (n+1) (fun i => decide (qNumer n a b u i/lineH n u +
    qLinear (lossDegree n+1) e 1 1 i ≤ (12776/10000-1-c)*coefficient n i))

theorem left_ok (hn : 9 ≤ n) (h : checkNear n a b u c e = true)
    (bounds : a < b ∧ b ≤ 1 ∧ u ≤ 1)
    (he : Loss n a b (fun i => (e i:ℝ))) (hp : Site n b c) :
    leftCost n a b u := by
  have h₀ : (a:ℝ) < b ∧ (b:ℝ) ≤ 1 ∧ (u:ℝ) ≤ 1 := by exact_mod_cast bounds
  refine NearRow.sound hn h₀.2.2 (c:=c) ⟨h₀.1,h₀.2.1,hp,he,?_⟩
  intro i hi
  have hc := of_decide_eq_true (Node.all_spec h i (Nat.lt_succ_of_le hi))
  have hr := Rat.cast_le (K:=ℝ) |>.mpr hc
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,
    Rat.cast_ofNat,numer_cast hn,h_cast,qLinear_cast,uni_cast] at hr
  exact hr

end Whitney.Maximum.Flow.Q
