import WhitneyLean
import WhitneyWork.MaximumBands

/-! Explicit threshold for the analytic part, using integer lower sums. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum


variable {n : ℕ}

def lowerSum : ℕ → ℕ
  | 0 => 0
  | k+1 => lowerSum k + 1000000000/(k+1)

theorem lowerSum_bound (k : ℕ) : (lowerSum k:ℝ) ≤ 1000000000*harmonicSum k := by
  induction k with
  | zero => simp [lowerSum,harmonicSum]
  | succ k ih =>
    rw [lowerSum,Kryakin.harmonic_succ,Nat.cast_add,mul_add,mul_one_div]
    refine add_le_add ih ((le_div_iff₀ (by positivity)).mpr ?_)
    exact_mod_cast Nat.div_mul_le_self 1000000000 (k+1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem lowerSum_4550 : lowerSum 4550 = 9000205861 := by decide +kernel

theorem harmonic_4550 (hn : 4550 ≤ n) : 9 ≤ harmonicSum n := by
  have he := lowerSum_bound 4550
  rw [lowerSum_4550] at he
  norm_num at he
  linarith only [he,harmonic_mono hn]

theorem from_4550 (hn : 4550 ≤ n) : W n < W 3 :=
  nine_strict (harmonic_4550 hn)

theorem established (hn : 0 < n) (hr : n ≤ 8 ∨ 4550 ≤ n) :
    W n ≤ W 3 ∧ (n ≠ 3 → W n < W 3) := by
  rcases hr with h|h
  · exact ⟨through_eight hn h,through_eight_strict hn h⟩
  · exact ⟨(from_4550 h).le,fun _ => from_4550 h⟩

theorem maximum_of_middle
    (hm : ∀ k : ℕ, 9 ≤ k → k < 4550 → FirstCell k) (hn : 0 < n) :
    W n ≤ W 3 ∧ (n ≠ 3 → W n < W 3) := by
  apply max_of_firstCell _ hn
  intro k hk
  rcases lt_or_ge k 4550 with h|h
  · exact hm k hk h
  · exact firstCell_nine (harmonic_4550 h)

end Whitney.Maximum
