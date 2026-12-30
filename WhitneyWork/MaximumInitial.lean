import WhitneyLean
import WhitneyWork.MaximumCells
import WhitneyWork.MaximumCharge

/-! The cutoff index bounds the positive parts of all later kernels. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Mid

variable {n j k : ℕ} {v : ℝ}

theorem cutoff (hn : 104 ≤ n) : 2 ≤ cut n ∧ cut n < middle n := by
  unfold cut middle
  split_ifs <;> omega

theorem point_compare (hj : j ∈ indices n) (hne : j ≠ middle n)
    (hk : k ∈ indices n) (hk' : k ≠ middle n) (hl : 2 ≤ k) (hle : k ≤ j)
    (hv : v ∈ Icc (0:ℝ) 1) :
    max (pointKernel n j v) 0 ≤ max (pointKernel n k v) 0 := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hl
  have hkp : 0 < (k:ℝ) := by linarith
  have hc : (k:ℝ) ≤ j := by exact_mod_cast hle
  have hu := div_le_div_of_nonneg_left hv.1 hkp hc
  have hp : 0 < 1-v/k := sub_pos.mpr ((div_lt_one hkp).mpr (by linarith [hv.2]))
  have h : kernel n j v ≤ kernel n k v := by
    apply le_of_mul_le_mul_left _ hp
    rw [← phi_factor hk hk', phi_factor hj hne]
    exact mul_le_mul_of_nonneg_right (by linarith) (kernel_nonneg _ _ hv.2)
  have he : (1-v/(j:ℝ))*pointKernel n j v ≤ (1-v/k)*pointKernel n k v := by
    rw [phi_point_identity hj hne,phi_point_identity hk hk']
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hv.1)
    exact (div_le_div_of_nonneg_left (kernel_nonneg n j hv.2) hkp hc).trans
      (div_le_div_of_nonneg_right h hkp.le)
  refine max_le ?_ (le_max_right _ _)
  rcases le_total (pointKernel n j v) 0 with hz|hz
  · exact hz.trans (le_max_right _ _)
  exact (le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right (sub_le_sub_left hu 1) hz).trans he)
    hp).trans (le_max_left _ _)

theorem one_price (hn : 104 ≤ n) (hu : n ≤ 249) (hh : 522/100 ≤ harmonicSum n)
    (hj : j ∈ indices n) (hne : j ≠ middle n) :
    (∫ v in (0:ℝ)..1, |pointKernel n j v|) + kernel n j 1 ≤ (price n j:ℝ) := by
  let k := min j (cut n)
  have hk : k ∈ indices n := mem_indices.mpr (by
    obtain ⟨hl,hu'⟩ := mem_indices.mp hj
    have := cutoff hn
    unfold k;omega)
  have hk' : k ≠ middle n := by have := cutoff hn; unfold k;omega
  have hcont (i : ℕ) : Continuous (fun v => max (pointKernel n i v) 0) :=
    (pointKernel_cont n i).max continuous_const
  have hpos : (∫ v in (0:ℝ)..1, max (pointKernel n j v) 0) ≤
      (area n (gapIndices n k):ℝ) := by
    refine le_trans ?_ (after_half hn hu hh hk)
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hcont j).intervalIntegrable _ _) ((hcont k).intervalIntegrable _ _) ?_
    intro v hv
    rcases le_total j (cut n) with he|he
    · simp [k,min_eq_left he]
    · refine point_compare hj hne hk hk' ?_ (min_le_left _ _) hv
      unfold k;rw [min_eq_right he];exact (cutoff hn).1
  have hneg : (fastArea (if j ≤ cut n then gapIndices n k else mainIndices n):ℝ) ≤
      ∫ v in (0:ℝ)..1, kernel n j v := by
    split
    · next hj' =>
      rw [fastArea_eq (gap_bounded (by omega) _),qArea_kernel,show k = j from min_eq_left hj']
    · rw [fastArea_eq (main_bounded (by omega)),qArea_phi]
      exact intervalIntegral.integral_mono_on zero_le_one
        ((phi_smooth n).continuous.intervalIntegrable _ _)
        ((kernel_smooth n j).continuous.intervalIntegrable _ _)
        (fun v hv => phi_le_kernel hj hne hv)
  have he : (∫ v in (0:ℝ)..1, |pointKernel n j v|) =
      2*(∫ v in (0:ℝ)..1, max (pointKernel n j v) 0) - ∫ v in (0:ℝ)..1, pointKernel n j v := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
      (((hcont j).intervalIntegrable _ _).const_mul _) ((pointKernel_cont n j).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro v _
    rcases le_total (pointKernel n j v) 0 with h|h
    · simp [max_eq_right h,abs_of_nonpos h]
    · simp only [max_eq_left h,abs_of_nonneg h]; ring
  rw [he,point_integral]
  change _ ≤ ((2*area n (gapIndices n k) -
    fastArea (if j ≤ cut n then gapIndices n k else mainIndices n):ℚ):ℝ)
  rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
  linarith only [hpos,hneg]

def initial (n : ℕ) :=
  ∑ j ∈ indices n, weight n j * ((∫ v in (0:ℝ)..1, |pointKernel n j v|) + kernel n j 1)

theorem initial_bound (hn : 104 ≤ n) (hu : n ≤ 249) (hh : 522/100 ≤ harmonicSum n) :
    initial n ≤ (total n:ℝ) := by
  unfold total initial
  rw [sum_indices,Rat.cast_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [Rat.cast_mul,qWeight_cast]
  by_cases hm : i+1 = middle n
  · rw [hm];simp [weight]
  exact mul_le_mul_of_nonneg_left (one_price hn hu hh (mem_indices.mpr ⟨by omega,by omega⟩) hm)
    (weight_nonneg _ _)

theorem har_cast (n : ℕ) : (qHar n:ℝ) = harmonicSum n := by
  simp [qHar,harmonicSum]

theorem bank_cast (n : ℕ) : (bank n:ℝ) = ∑ i ∈ indices n, weight n i := by
  simp [bank,sum_indices,qWeight_cast]

theorem toll_cast (n : ℕ) : (toll n:ℝ) = ∑ i ∈ indices n, Shift.charge n i := by
  simp [toll,sum_indices,Shift.charge,Shift.h,qCharge,qAlpha,qLeftWeight_cast,Kryakin.alpha]

structure Good (n : ℕ) : Prop where
  hn : 104 ≤ n
  hu : n ≤ 249
  lo : 522/100 ≤ harmonicSum n
  hi : harmonicSum n ≤ 61/10
  budget : initial n ≤ 2841/10000
  net : initial n - (∑ i ∈ indices n, weight n i) / harmonicSum n ≤ 941/10000
  travel : ∑ i ∈ indices n, Shift.charge n i ≤ 118/100

theorem certify (hn : 104 ≤ n) (hu : n ≤ 249) (he : test n = true) : Good n := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨hb,hc⟩,hd⟩,hl⟩,hh⟩,_⟩,_⟩ := he
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hb' := (Rat.cast_le (K := ℝ)).mpr hb
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  have hd' := (Rat.cast_le (K := ℝ)).mpr hd
  norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub,bank_cast,har_cast,toll_cast]
    at hh' hl' hb' hc' hd'
  have hll : 522/100 ≤ harmonicSum n := by linarith only [hl']
  have ht := initial_bound hn hu hll
  exact ⟨hn,hu,hll,by linarith only [hh'],by linarith only [ht,hb'],by linarith only [ht,hc'],by linarith only [hd']⟩

end Mid
end Whitney.Maximum
