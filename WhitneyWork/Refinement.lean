import WhitneyLean
import WhitneyWork.Contacts

/-!
The input is a covering by finite identities, as checked outside Lean.
The tests in sums.json are not evaluated by this file.
-/
open scoped ENNReal
namespace Whitney.Refinement

/-- After evaluating the arguments at p and r, each weighted identity
holds for every function with the indicated four values. -/
def Certificate (p r K : ℝ) : Prop :=
  ∃ (n m : ℕ) (x h w : Fin n → ℝ) (t c : Fin m → ℝ) (C : ℝ),
    (∀ i, ∀ j : ℕ, j ≤ 3 → x i + j*h i ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ j, t j ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ (v : ℝ → ℝ) (A : ℝ), v 0 = A → v p = -A → v (1-r) = A → v 1 = -A →
      ∑ i, w i * diff 3 (h i) v (x i) = C*A + ∑ j, c j * v (t j)) ∧
    0 < C - ∑ j, |c j| ∧
    ∑ i, |w i| ≤ K * (C - ∑ j, |c j|)

variable {v : ℝ → ℝ} {A p r K : ℝ}

theorem Certificate.bound (cert : Certificate p r K) (H : Contacts.Profile v A p r) :
    A ≤ K := by
  obtain ⟨n,m,x,h,w,t,c,C,steps,pts,eqn,pos,cost⟩ := cert
  have up : ∑ i, w i * diff 3 (h i) v (x i) ≤ ∑ i, |w i| := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      _ ≤ |w i * diff 3 (h i) v (x i)| := le_abs_self _
      _ = |w i| * |diff 3 (h i) v (x i)| := abs_mul _ _
      _ ≤ |w i| * 1 := mul_le_mul_of_nonneg_left (H.steps _ _ (steps i)) (abs_nonneg _)
      _ = _ := mul_one _
  have low : ∑ j, -(c j * v (t j)) ≤ ∑ j, |c j| * A := by
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      _ ≤ |c j * v (t j)| := neg_le_abs _
      _ = |c j| * |v (t j)| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (H.bound _ (pts j)) (abs_nonneg _)
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
  rw [eqn v A H.zero H.first H.second H.last] at up
  exact le_of_mul_le_mul_right (by linarith) pos

private theorem diff_three (v : ℝ → ℝ) (a b c d : ℝ)
    (h : b-a = c-b) (k : c-b = d-c) :
    diff 3 (b-a) v a = v a - 3*v b + 3*v c - v d := by
  simp only [diff, Finset.sum_range_succ, Finset.sum_range_zero]
  have h1 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num [Nat.choose]
  have h2 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num [Nat.choose]
  rw [h1,h2]
  push_cast
  rw [show a+0*(b-a) = a by ring, show a+1*(b-a) = b by ring,
    show a+2*(b-a) = c by linarith, show a+3*(b-a) = d by linarith]
  simp
  ring

/-- The only case disposed of without tabulated coefficients. -/
theorem close_pair (H : Contacts.Profile v A p r)
    (hq : 1-r ≤ 2/3) (hp : 1-r ≤ 2*p) : A ≤ 1/4 := by
  let a := 2*p-(1-r)
  let d := 2*(1-r)-p
  have ha : 0 ≤ a := by unfold a; linarith
  have hd : d ≤ 1 := by unfold d; linarith [H.left]
  have step := H.steps a (p-a) (by
    intro j hj
    interval_cases j <;> norm_num [a] <;> constructor <;>
      linarith [H.middle,H.left])
  rw [diff_three v a p (1-r) d (by unfold a; ring) (by unfold d; ring),
    H.first,H.second] at step
  have ha' := H.bound a ⟨ha,by unfold a; linarith [H.middle]⟩
  have hd' := H.bound d ⟨by unfold d; linarith [H.left,H.middle], hd⟩
  linarith [(abs_le.mp step).2,(abs_le.mp ha').1,(abs_le.mp hd').2]

/-- Every admissible pair outside the elementary case needs a finite sum. -/
def Covers (K : ℝ) : Prop :=
  ∀ p r : ℝ, 0 < p → p ≤ r → p < 1-r → (2/3 < 1-r ∨ 2*p < 1-r) →
    Certificate p r K

theorem transfer (hK : 1/4 ≤ K) (cover : Covers K) :
    W 3 ≤ ENNReal.ofReal K := by
  apply Contacts.transfer (by linarith)
  intro v A p r pr H
  by_cases e : 2/3 < 1-r ∨ 2*p < 1-r
  · exact (cover p r H.left pr H.middle e).bound H
  · push Not at e
    exact (close_pair H e.1 e.2).trans hK

theorem global_of_cover (cover : Covers (79822237876/123987846245)) :
    W 3 < 197/306 := by
  have h := transfer (by norm_num) cover
  have eq : ENNReal.ofReal ((197:ℝ)/306) = 197/306 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← eq]
  exact lt_of_le_of_lt h ((ENNReal.ofReal_lt_ofReal_iff (by norm_num :
    (0:ℝ) < 197/306)).mpr (by norm_num))

theorem band_of_cover (H : Contacts.Profile v A p r) (lo : 1/64 ≤ p)
    (pr : p ≤ r) (hi : r ≤ 1/48)
    (cover : ∀ x y : ℝ, 1/64 ≤ x → x ≤ y → y ≤ 1/48 →
      Certificate x y (636915645183/990758910410)) :
    A ≤ 636915645183/990758910410 ∧ A < 9/14 := by
  have h := (cover p r lo pr hi).bound H
  exact ⟨h,h.trans_lt (by norm_num)⟩

theorem gap : (197 : ℝ)/306 - 9/14 = 1/1071 ∧
    (47 : ℝ)/73 - 197/306 = 1/22338 := by norm_num

#print axioms Certificate.bound
#print axioms close_pair
#print axioms transfer
#print axioms global_of_cover
#print axioms band_of_cover
#print axioms gap

end Whitney.Refinement
