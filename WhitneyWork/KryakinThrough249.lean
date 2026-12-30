import WhitneyLean
import WhitneyWork.Kryakin
import WhitneyWork.KryakinPrimitive
import WhitneyWork.KryakinReduction
import WhitneyWork.KryakinOrders
import WhitneyWork.KryakinMeans
import WhitneyWork.KryakinThree
import WhitneyWork.KryakinFour
import WhitneyWork.KryakinSaving
import WhitneyWork.KryakinGrid
import WhitneyWork.KryakinFive
import WhitneyWork.KryakinSix
import WhitneyWork.KryakinSevenToNine
import WhitneyWork.KryakinTenEleven
import WhitneyWork.KryakinTwelve
import WhitneyWork.KryakinThirteen
import WhitneyWork.KryakinFourteen
import WhitneyWork.KryakinResults
import WhitneyWork.KryakinAdjacent
import WhitneyWork.KryakinWeights
import WhitneyWork.KryakinInside
import WhitneyWork.KryakinScale
import WhitneyWork.KryakinDeviation
import WhitneyWork.KryakinBernstein
import WhitneyWork.KryakinBernsteinOps
import WhitneyWork.KryakinNumeric
import WhitneyWork.KryakinFinite
import WhitneyWork.KryakinTwentyFiveToThirty
import WhitneyWork.KryakinPair
import WhitneyWork.KryakinThirtyOneToFifty
import WhitneyWork.KryakinFiftyOneToSixty
import WhitneyWork.KryakinTheorem
import WhitneyWork.KryakinPacked
import WhitneyWork.KryakinOrders61To126
import WhitneyWork.KryakinOrders127To159
import WhitneyWork.KryakinOrders160To182
import WhitneyWork.KryakinOrders183To201
import WhitneyWork.KryakinOrders202To216
import WhitneyWork.KryakinOrders217To229
import WhitneyWork.KryakinOrders230To240
import WhitneyWork.KryakinOrders241To249
import WhitneyWork.KryakinPackingProof

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/-! Finite part of Theorem 1 of V5. -/

theorem fastPair_lt_93 (hl : 61 ≤ n) (hu : n ≤ 249) : fastPair n < 93/100 := by
  rcases le_or_gt n 126 with h126|h126
  · exact packed_range_61_126 (by omega) h126
  rcases le_or_gt n 159 with h159|h159
  · exact packed_range_127_159 (by omega) h159
  rcases le_or_gt n 182 with h182|h182
  · exact packed_range_160_182 (by omega) h182
  rcases le_or_gt n 201 with h201|h201
  · exact packed_range_183_201 (by omega) h201
  rcases le_or_gt n 216 with h216|h216
  · exact packed_range_202_216 (by omega) h216
  rcases le_or_gt n 229 with h229|h229
  · exact packed_range_217_229 (by omega) h229
  rcases le_or_gt n 240 with h240|h240
  · exact packed_range_230_240 (by omega) h240
  exact packed_range_241_249 (by omega) hu

theorem kernelBound_lt_93_61_249 (hl : 61 ≤ n) (hu : n ≤ 249) :
    kernelBound n < 93/100 := by
  have he : (fastPair n : ℝ) < ((93/100:ℚ) : ℝ) := Rat.cast_lt.mpr (fastPair_lt_93 hl hu)
  rw [fastPair_eq (by omega)] at he
  push_cast at he
  exact (kernelBound_le_qPair (by omega)).trans_lt he

theorem kernelBound_lt_99_31_249 (hl : 31 ≤ n) (hu : n ≤ 249) :
    kernelBound n < 99/100 := by
  rcases le_or_gt n 60 with h|h
  · exact kernelBound_lt_99_31_60 hl h
  · exact (kernelBound_lt_93_61_249 h hu).trans (by norm_num)

theorem kernelBound_lt_one_15_249 (hl : 15 ≤ n) (hu : n ≤ 249) : kernelBound n < 1 := by
  rcases le_or_gt n 30 with h|h
  · exact kernelBound_lt_one_15_30 hl h
  · exact (kernelBound_lt_99_31_249 h hu).trans (by norm_num)

/-- The exact constant and strict inequality below the analytic range. -/
theorem theorem_one_through_249 (hn : 0 < n) (hu : n ≤ 249) :
    IsLeast {K : ℝ≥0∞ | IsMeanBound n K} 1 ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ¬ EqOn g (fun t => (meanPoly n g).eval t) (Icc 0 1) →
      supDist g (fun t => (meanPoly n g).eval t) (Icc 0 1) < modulus n g (Icc 0 1) := by
  rcases le_or_gt n 14 with h|h
  · exact theorem_one_through_fourteen hn h
  · exact theorem_one_of_kernel h (kernelBound_lt_one_15_249 h hu)

end Whitney.Kryakin
