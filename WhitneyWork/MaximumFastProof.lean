import WhitneyLean
import WhitneyWork.MaximumFast
import WhitneyWork.MaximumInitial

/-! Correctness of the tabulated coefficients and bounds. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Mid.Input
variable {n : ℕ} {x : Input}

theorem exactA (h : x.a (n/2) = 1) (hs : ∀ i < n/2, x.recurrence n i)
    (j : ℕ) : x.a (min j (n-j)) = qAlpha n j := by
  suffices hh : ∀ k i : ℕ, i + k = n/2 → x.a i = qLeftWeight n i k by
    exact hh _ _ (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [show i = n/2 by omega, h, qLeftWeight]
  | succ k ih =>
    intro i hi
    rw [qLeftWeight, ← ih (i+1) (by omega)]
    exact hs i (by omega)

theorem fast_certify (hn : 104 ≤ n) (hu : n ≤ 249) (he : x.check n = true) : Good n := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hs⟩,hp⟩,hb⟩,hc⟩,hd⟩,hl⟩,hh⟩ := he
  have hw (j : ℕ) : x.w n j = qWeight n j := by
    unfold w
    rw [exactA ha hs]
    rfl
  have hmass : x.mass n = bank n := by simp only [mass,bank,hw]
  have hdist : x.distance n = toll n := by
    unfold distance toll qCharge
    simp only [exactA ha hs]
  have hm : total n ≤ x.money n := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hw]
    have hpos : 0 ≤ qWeight n (i+1) := by
      apply (Rat.cast_nonneg (K := ℝ)).mp
      rw [qWeight_cast]
      exact weight_nonneg _ _
    apply mul_le_mul_of_nonneg_left _ hpos
    rcases le_or_gt (i+1) (cut n) with hi|hi
    · rw [min_eq_left (by omega : i+1 ≤ cut n+1)]
      exact hp i (by omega)
    rw [min_eq_right (by omega : cut n+1 ≤ i+1)]
    have heq : price n (i+1) = price n (cut n+1) := by
      simp only [price,min_eq_right hi.le,min_eq_right (Nat.le_succ _),
        ite_eq_right (not_le.mpr hi),ite_eq_right (Nat.not_succ_le_self _)]
    rw [heq]
    exact hp _ (by omega)
  rw [hmass] at hc
  rw [hdist] at hd
  apply certify hn hu
  simp only [test,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨hm.trans hb,(sub_le_sub hm le_rfl).trans hc⟩,hd⟩,hl⟩,hh⟩,
    le_trans (by decide : 1 ≤ 2) (cutoff hn).1⟩,(cutoff hn).2⟩

end Mid.Input
end Whitney.Maximum
