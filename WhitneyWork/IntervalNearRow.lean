import WhitneyLean
import WhitneyWork.IntervalSlopeRatio

/-! A coefficient check on [a,b] in a moving-grid band. The last condition
in NearRow has no quantifiers over the unit interval. -/
open Set Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

open Shift
variable {n : ℕ} {a b z t u c : ℝ} {e : ℕ → ℝ}

def quotientCoeffs (n : ℕ) (a b u : ℝ) (i : ℕ) :=
  max (diffSlope n a b u i/h n a) (diffSlope n a b u i/h n b)

def numerCoeffs (n : ℕ) (a b u : ℝ) (i : ℕ) :=
  ((slopePoly n 0-slopePoly n u)*unity n i + quotientCoeffs n a b u i) -
    ((1-2/(n:ℝ))*u)*(unity n i-liftedPhi n a b i)

theorem h_anti (n : ℕ) (he : a ≤ b) : h n b ≤ h n a :=
  sub_le_sub_left (div_le_div_of_nonneg_right he (Nat.cast_nonneg _)) _

theorem h_pos (hn : 9 ≤ n) (hb : b ≤ 1) : 0 < h n b := by
  have hh : (9:ℝ) ≤ n := by exact_mod_cast hn
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (n:ℝ))).mpr (by linarith))

theorem numer_upper (hn : 9 ≤ n) (hab : a < b) (hb : b ≤ 1) (ht : t ∈ Icc a b) :
    shiftNumerator n t u ≤ bernValue n (numerCoeffs n a b u) (localZ a b t) := by
  have he : ∀ i ≤ n, diffSlope n a b u i / h n t ≤ quotientCoeffs n a b u i :=
    fun _ _ => quotient_le (h_pos hn hb) (h_anti n ht.2) (h_anti n ht.1)
  have he' := order_bern he (localZ_mem hab ht)
  rw [div_value,diffSlope_repr hn hab] at he'
  unfold numerCoeffs
  rw [sub_value,add_value,scaled_value,scaled_value,sub_value,lift_phi hn,localZ_eq hab,one_repr]
  unfold shiftNumerator inc
  linarith only [he']

def raisedLoss (n : ℕ) (e : ℕ → ℝ) := bernLinear (lossDegree n+1) e 1 1

theorem raised_loss (hn : 9 ≤ n) (a b t : ℝ) (e : ℕ → ℝ) :
    bernValue n (raisedLoss n e) (localZ a b t) = curve n a b e t := by
  have hh := bern_linear (lossDegree n+1) e 1 1 (localZ a b t)
  rw [show lossDegree n+1+1=n by unfold lossDegree;omega,one_mul,one_mul,
    sub_add_cancel,one_mul] at hh
  exact hh

structure NearRow (n : ℕ) (a b u c : ℝ) (e : ℕ → ℝ) : Prop where
  length : a < b
  right : b ≤ 1
  node : Site n b c
  loss : Loss n a b e
  compare : ∀ i ≤ n, numerCoeffs n a b u i / h n u + raisedLoss n e i ≤
      (cap-1-c)*unity n i

theorem NearRow.sound (hn : 9 ≤ n) (hu : u ≤ 1) (H : NearRow n a b u c e) :
    leftCost n a b u := by
  intro t ht hp
  refine ⟨_,H.loss.site hn H.length H.right H.node ht hp,?_⟩
  have he := order_bern H.compare (localZ_mem H.length ht)
  rw [add_value,div_value,raised_loss hn,scaled_value,one_repr,mul_one] at he
  have ha := div_le_div_of_nonneg_right (numer_upper (u := u) hn H.length H.right ht)
    (h_pos hn hu).le
  linarith only [ha,he]

theorem near_join {s : ℝ} (h₁ : leftCost n a s u) (h₂ : leftCost n s b u) :
    leftCost n a b u := by
  intro t ht hp
  rcases le_total t s with h|h
  · exact h₁ t ⟨ht.1,h⟩ hp
  · exact h₂ t ⟨h,ht.2⟩ hp

end Whitney.Maximum.Flow
