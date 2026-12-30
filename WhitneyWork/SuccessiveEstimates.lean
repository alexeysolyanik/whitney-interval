import WhitneyLean
import WhitneyWork.Refinement

/-!
The four contacts and the successive estimates of 30 December.
Theorems in this file verify the deduction from a system of finite sums.
The assertion that the particular numerical tables cover every parameter
pair is an explicit hypothesis. No external computation is used as an axiom.
-/
open scoped ENNReal
open Set
noncomputable section
namespace Whitney.Successive

/-- After collecting the four contacts and a distinguished term at y,
the remaining terms have coefficients c. The steps may have either sign. -/
structure Row (p r : ℝ) where
  n : ℕ
  m : ℕ
  x : Fin n → ℝ
  h : Fin n → ℝ
  w : Fin n → ℝ
  z : Fin m → ℝ
  c : Fin m → ℝ
  C : ℝ
  β : ℝ
  y : ℝ
  steps : ∀ i, ∀ j : ℕ, j ≤ 3 → x i + j * h i ∈ Icc (0:ℝ) 1
  collect : ∀ (g : ℝ → ℝ) (A : ℝ),
    g 0 = A → g p = -A → g (1-r) = A → g 1 = -A →
    ∑ i, w i * diff 3 (h i) g (x i) =
      C * A - β * g y + ∑ j, c j * g (z j)

variable {p r A T : ℝ} {g : ℝ → ℝ}

def Row.B (R : Row p r) := ∑ i, |R.w i|
def Row.L (R : Row p r) := R.C + R.β - ∑ j, |R.c j|
def Row.credit (R : Row p r) (d : Fin R.m → ℝ) := ∑ j, |R.c j| * d j

/-- P p r y b records a lower bound b for A + g(y). -/
abbrev Estimates := ℝ → ℝ → ℝ → ℝ → Prop

def Valid (T : ℝ) (P : Estimates) : Prop :=
  ∀ ⦃p r A : ℝ⦄ ⦃g : ℝ → ℝ⦄, Contacts.Profile g A p r → T ≤ A →
    ∀ ⦃y b : ℝ⦄, P p r y b → b ≤ A + g y

/-- For a negative coefficient, use the reflected function with p and r
interchanged. There is no ordering restriction on the intermediate rows. -/
def Row.Uses (R : Row p r) (P : Estimates) (d : Fin R.m → ℝ) :=
  ∀ j, if 0 ≤ R.c j then P p r (R.z j) (d j) else P r p (1 - R.z j) (d j)

/-- Each bound in d must be available before the current round. -/
theorem Row.balance (R : Row p r) (H : Contacts.Profile g A p r) (ht : T ≤ A)
    {P : Estimates} (good : Valid T P) {d : Fin R.m → ℝ} (used : R.Uses P d) :
    R.L * A + R.credit d ≤ R.B + R.β * (A + g R.y) := by
  have up : ∑ i, R.w i * diff 3 (R.h i) g (R.x i) ≤ R.B := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (H.steps _ _ (R.steps i)))
  rw [R.collect g A H.zero H.first H.second H.last] at up
  have low : R.credit d ≤ (∑ j, |R.c j|) * A + ∑ j, R.c j * g (R.z j) := by
    rw [Row.credit, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := used j
    split at hj
    · rename_i h
      rw [abs_of_nonneg h, ← mul_add]
      exact mul_le_mul_of_nonneg_left (good H ht hj) h
    · rename_i h
      have hh : d j ≤ A + -g (1 - (1 - R.z j)) := good H.reflect ht hj
      rw [sub_sub_cancel] at hh
      rw [abs_of_neg (lt_of_not_ge h)]
      have hm := mul_le_mul_of_nonneg_left hh (neg_nonneg.mpr (le_of_not_ge h))
      linarith only [hm]
  unfold Row.L
  linarith only [up, low]

/-- At stage zero only the trivial bound is available. The next stage
can retain a bound or use one more sum of differences. -/
def stage (T : ℝ) : ℕ → Estimates
  | 0 => fun _ _ y b => y ∈ Icc (0:ℝ) 1 ∧ b ≤ 0
  | k+1 => fun p r y b => stage T k p r y b ∨
    ∃ (R : Row p r) (d : Fin R.m → ℝ),
      R.y = y ∧ 0 < R.β ∧ 0 ≤ R.L ∧ R.Uses (stage T k) d ∧
      R.β * b ≤ R.L * T + R.credit d - R.B

theorem stage_valid (T : ℝ) (k : ℕ) : Valid T (stage T k) := by
  induction k with
  | zero =>
    intro p r A g H _ y b hb
    change y ∈ Icc (0:ℝ) 1 ∧ b ≤ 0 at hb
    linarith only [hb.2, (abs_le.mp (H.bound y hb.1)).1]
  | succ k ih =>
    intro p r A g H ht y b hb
    rw [stage] at hb
    rcases hb with old | ⟨R,d,rfl,hβ,hL,used,cost⟩
    · exact ih H ht old
    · apply le_of_mul_le_mul_left _ hβ
      linarith only [cost, R.balance H ht ih used, mul_le_mul_of_nonneg_left ht hL]

/-- A final row has no distinguished term. Its strict inequality at T
is tested with lower bounds from at most k rounds. -/
def Cover (T : ℝ) (k : ℕ) : Prop :=
  ∀ p r : ℝ, 0 < p → p ≤ r → 2*p < 1-r →
    ∃ (R : Row p r) (d : Fin R.m → ℝ),
      R.β = 0 ∧ 0 < R.L ∧ R.Uses (stage T k) d ∧ R.B < R.L*T + R.credit d

theorem third_of_cover {k : ℕ} (ht : 1/4 ≤ T) (tables : Cover T k) :
    W 3 ≤ ENNReal.ofReal T := by
  apply Contacts.transfer (by linarith only [ht])
  intro g A p r pr H
  by_cases h : 2*p < 1-r
  · by_contra! hA
    obtain ⟨R,d,hβ,hL,used,cost⟩ := tables p r H.left pr h
    have hu := R.balance H hA.le (stage_valid T k) used
    rw [hβ, zero_mul, add_zero] at hu
    linarith only [hu,cost,mul_le_mul_of_nonneg_left hA.le hL.le]
  · have hm := le_of_not_gt h
    exact (Refinement.close_pair H (by linarith only [hm,pr]) hm).trans ht

end Whitney.Successive
