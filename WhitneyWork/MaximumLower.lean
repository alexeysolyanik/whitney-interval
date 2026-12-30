import WhitneyLean
import WhitneyWork.MaximumCert
import WhitneyWork.MaximumBlock0
import WhitneyWork.MaximumBlock1
import WhitneyWork.MaximumBlock2
import WhitneyWork.MaximumBlock3
import WhitneyWork.MaximumBlock4
import WhitneyWork.MaximumBlock5
import WhitneyWork.MaximumBlock6
import WhitneyWork.MaximumBlock7

/-! The lower estimate needed in V7, Theorem 4. We need only a
separating constant, so a table of 820 points suffices. -/
open scoped ENNReal
open Set Polynomial Filter
noncomputable section
namespace Whitney.Maximum

theorem checked : exampleTable.valid := by
  apply Table.valid_of_batch
  intro k hk
  interval_cases k
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27
  · exact block_28
  · exact block_29
  · exact block_30
  · exact block_31

theorem lower_star : ENNReal.ofReal (128426000 / 200000006) ≤ WStar 3 := by
  have H := Table.make_sample checked (by decide)
  have he := H.lower (m := 373248) (by decide)
  have hz : exampleTable.Z 0 = 95637418 := by decide +kernel
  have hm : exampleTable.Z 373248 = -32788582 := by decide +kernel
  have hb : exampleTable.B = 100000003 := rfl
  rw [Table.sample_eq le_rfl, Table.sample_eq (by decide : (0:ℤ) ≤ 373248),hb,
    show (0:ℤ).toNat = 0 by rfl,show (373248:ℤ).toNat = 373248 by rfl,hz,hm] at he
  norm_num at he ⊢
  exact he

theorem lower_three : ENNReal.ofReal (642124 / 1000000) < W 3 :=
  lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
    (lower_star.trans (WStar_le_W 3))

theorem compare {n : ℕ} (h : W n ≤ ENNReal.ofReal (642124 / 1000000)) :
    W n < W 3 := h.trans_lt lower_three

theorem first_lt : W 1 < W 3 := by
  apply compare
  rw [W_one, ← ENNReal.ofReal_one,← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem second_lt : W 2 < W 3 :=
  compare (W_two_le.trans (ENNReal.ofReal_le_ofReal (by norm_num)))

theorem through_three {n : ℕ} (hn : 0 < n) (hu : n ≤ 3) : W n ≤ W 3 := by
  interval_cases n
  · exact first_lt.le
  · exact second_lt.le
  · exact le_rfl

end Whitney.Maximum
