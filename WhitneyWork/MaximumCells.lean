import WhitneyLean
import WhitneyWork.MaximumPack
import WhitneyWork.KryakinLargeR

/-! Exact upper sums for the positive part of the point kernel. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Mid

variable {n j : ℕ}

theorem bill_sound (hn : 104 ≤ n) (j : ℕ) {a h : ℚ} (hh : 0 < h) :
    let l := gapIndices n j
    (∫ v in (a:ℝ)..(a:ℝ)+h, max (pointKernel n j v) 0) ≤
      (bill l.length (qProduct a h l) a h:ℝ) := by
  let l := gapIndices n j
  have hl := gapIndices_nodup n j
  have hp := gapIndices_pos (by omega : 15 ≤ n) j
  let d := l.length-1
  have hlen : d+1 = l.length := Nat.sub_add_cancel hp
  have hg (z : ℝ) : kernel n j (a+(h:ℝ)*z) =
      bernValue (d+1) (productCoeffs a h l) z := by
    rw [hlen,← gapIndices_prod]
    exact list_cell hl _ _ _
  have hx : (0:ℝ) < h := by exact_mod_cast hh
  have he := bern_difference_integral d (productCoeffs a h l) (fun _ => 0) hx
    (kernel_smooth n j) (W := fun _ => 0) continuous_const hg (fun z => by simp [bernValue])
  rw [hlen] at he
  simp only [mul_zero,sub_zero] at he
  dsimp only
  simp only [bill,Rat.cast_mul,qPositive_cast,positiveArea,qLinear_cast,qDiff_cast,
    qProduct_cast,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
  simp only [bernGap,sub_zero] at he
  exact he

theorem subtotal_sound (hn : 104 ≤ n) (hu : n ≤ 249) (j : ℕ) {a b : ℕ}
    (hab : a < b) (hb : b ≤ 16) :
    (∫ v in (a:ℝ)/16..(b:ℝ)/16, max (pointKernel n j v) 0) ≤
      (subtotal a b (gapIndices n j):ℝ) := by
  rw [subtotal,quick_eq (gap_bounded (by omega) j) (by omega) hb]
  have hh : 0 < ((b:ℚ)-a)/16 := div_pos (sub_pos.mpr (by exact_mod_cast hab)) (by norm_num)
  have he := bill_sound hn j (a := (a:ℚ)/16) hh
  simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_sub] at he
  rw [show (a:ℝ)/16+((b:ℝ)-a)/16 = b/16 by ring] at he
  exact he

theorem first_half (hn : 104 ≤ n) (hu : n ≤ 249) (j : ℕ) :
    (∫ v in (0:ℝ)..1/2, max (pointKernel n j v) 0) ≤ (area n (gapIndices n j):ℝ) := by
  unfold area
  split
  · have hi : Continuous (fun v => max (pointKernel n j v) 0) :=
      (pointKernel_cont n j).max continuous_const
    have H := hi.intervalIntegrable (μ := volume)
    have h₀ := subtotal_sound hn hu j (by decide : 0 < 5) (by decide)
    have h₁ := subtotal_sound hn hu j (by decide : 5 < 6) (by decide)
    have h₂ := subtotal_sound hn hu j (by decide : 6 < 7) (by decide)
    have h₃ := subtotal_sound hn hu j (by decide : 7 < 8) (by decide)
    simp only [Rat.cast_add]
    have ht := add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃
    rw [intervalIntegral.integral_add_adjacent_intervals (H _ _) (H _ _),
        intervalIntegral.integral_add_adjacent_intervals (H _ _) (H _ _),
        intervalIntegral.integral_add_adjacent_intervals (H _ _) (H _ _)] at ht
    rw [Nat.cast_zero,zero_div,show ((8:ℕ):ℝ)/16 = 1/2 by norm_num] at ht
    exact ht
  · rw [fast_left (gap_bounded (by omega) j)]
    have he := bill_sound hn j (a := 0) (h := 1/2) (by norm_num)
    simp only [Rat.cast_zero,zero_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at he
    exact he

theorem after_half (hn : 104 ≤ n) (hu : n ≤ 249) (hh : 522/100 ≤ harmonicSum n)
    (hj : j ∈ indices n) :
    (∫ v in (0:ℝ)..1, max (pointKernel n j v) 0) ≤ (area n (gapIndices n j):ℝ) := by
  have hm := recip_anti (i := 52) (j := middle n) (by decide) (by unfold middle;omega)
  have he := erase_sum_lower (indices n) j
  rw [harmonic_indices] at he
  have hj' := recip_anti (by decide : 0 < 1) (mem_indices.mp hj).1
  norm_num [show recip 1 = 1 by norm_num [recip],show recip 52 = 1/52 by norm_num [recip] ] at hm hj'
  let s := ∑ i ∈ ((indices n).erase j).erase (middle n), recip i
  have hs : 4 ≤ s := by unfold s;linarith only [hh,hm,hj',he,erase_sum_lower ((indices n).erase j) (middle n)]
  have he' : (∫ v in (1:ℝ)/2..1, max (pointKernel n j v) 0) =
      ∫ _ in (1:ℝ)/2..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (by norm_num : (1:ℝ)/2 ≤ 1)] at hv
    apply max_eq_right
    refine (pointKernel_upper n j (s := s) rfl ⟨by linarith [hv.1],hv.2⟩).trans ?_
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hv.1]) (kernel_nonneg _ _ hv.2)
  have ht : Continuous (fun v => max (pointKernel n j v) 0) :=
    (pointKernel_cont n j).max continuous_const
  have H := ht.intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (H 0 (1/2)) (H (1/2) 1), he']
  simpa using first_half hn hu j

end Mid
end Whitney.Maximum
