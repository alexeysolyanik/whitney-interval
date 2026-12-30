import WhitneyLean
import WhitneyWork.IntervalShort103

/-! The estimates for the least constants and the approximation inequality
for an arbitrary continuous function on a nondegenerate compact interval. -/
open scoped ENNReal
open Set
namespace Whitney.Interval
open Maximum.Flow

variable {n : ℕ} {a b : ℝ} {f : ℝ → ℝ}

theorem third :
    ENNReal.ofReal (6425601/10000000) ≤ W 3 ∧ W 3 ≤ ENNReal.ofReal (64357/100000) :=
  Fixed.third

theorem other (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (642124/1000000) :=
  Short.bound103 hn hne

theorem comparison (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  Short.comparison103 hn hne

theorem compact (hab : a < b) (hn : 0 < n) (hne : n ≠ 3) :
    whitneyConst n (Icc a b) ≤ ENNReal.ofReal (64256/100000) ∧
    ENNReal.ofReal (64256/100000) < whitneyConst 3 (Icc a b) ∧
    whitneyConst 3 (Icc a b) ≤ ENNReal.ofReal (64357/100000) := by
  simpa only [whitneyConst_Icc hab] using comparison hn hne

theorem strict (hn : 0 < n) (hne : n ≠ 3) : W n < W 3 :=
  (comparison hn hne).1.trans_lt (comparison hn hne).2.1

theorem maximum (hn : 0 < n) : W n ≤ W 3 := by
  by_cases e : n = 3
  · exact e ▸ le_rfl
  · exact (strict hn e).le

theorem unique (hn : 0 < n) : W n = W 3 ↔ n = 3 :=
  ⟨fun e => by_contra fun h => (strict hn h).ne e,fun h => congrArg W h⟩

theorem finite_modulus (n : ℕ) (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    modulus n f (Icc a b) ≠ ∞ := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hf.abs
  suffices modulus n f (Icc a b) ≤ ENNReal.ofReal (2^n*|f x|) from
    ne_of_lt (this.trans_lt ENNReal.ofReal_lt_top)
  apply modulus_le_iff.mpr
  intro t h ht
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_diff_le n h t f (fun j hj => hx (ht j hj)))

theorem inequality (hab : a < b) (hn : 0 < n) (hf : ContinuousOn f (Icc a b)) :
    bestApprox n f (Icc a b) ≤ W n * modulus n f (Icc a b) := by
  have hw : whitneyConst n (Icc a b) ≠ ∞ := by
    rw [whitneyConst_Icc hab]
    exact ne_of_lt (((maximum hn).trans third.2).trans_lt ENNReal.ofReal_lt_top)
  rw [← whitneyConst_Icc hab]
  exact isWhitneyBound_whitneyConst hw f hf (finite_modulus n hab hf)

theorem uniform (hab : a < b) (hn : 0 < n) (hf : ContinuousOn f (Icc a b)) :
    bestApprox n f (Icc a b) ≤ ENNReal.ofReal (64357/100000) * modulus n f (Icc a b) :=
  (inequality hab hn hf).trans (mul_le_mul_left ((maximum hn).trans third.2) _)

theorem except_three (hab : a < b) (hn : 0 < n) (hne : n ≠ 3)
    (hf : ContinuousOn f (Icc a b)) :
    bestApprox n f (Icc a b) ≤ ENNReal.ofReal (642124/1000000) * modulus n f (Icc a b) :=
  (inequality hab hn hf).trans (mul_le_mul_left (other hn hne) _)

end Whitney.Interval

