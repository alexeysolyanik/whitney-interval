import WhitneyLean
import WhitneyWork.IntervalKernel

/-! The two-point estimate before maximizing over a band. -/
open scoped Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

variable {n : ℕ} {f : ℝ → ℝ} {a b s x y z C : ℝ}

def part (n : ℕ) (f : ℝ → ℝ) (x : ℝ) := f x - rem n f x
def variation (n : ℕ) (x s C : ℝ) :=
  2 * (posArea x (1/s) (small n C s) + posArea (1/s) 1 (big n C))

theorem main_bound (H : Normalized n f)
    (hx : 0 < x) (hs : 1 ≤ s) (hy : s*x ≤ 1) (he : C = x*(phi n x - phi n (s*x))) :
    |part n f (s*x) - part n f x| ≤ variation n x s C := by
  have sp : 0 < s := by linarith
  have hxy : x ≤ s*x := le_mul_of_one_le_left hx.le hs
  have hc : 0 ≤ C := he.symm ▸ mul_nonneg hx.le (sub_nonneg.mpr (phi_decrease n hxy hy))
  have hz : x ≤ 1/s := (le_div_iff₀ sp).mpr (by rwa [mul_comm])
  have hu : 1/s ≤ 1 := (div_le_one sp).mpr hs
  have hb := hxy.trans hy
  let l (r : ℝ) := s*psi n (s*r)
  have hl : Continuous l := continuous_const.mul
    ((psi_cont n).comp (continuous_const.mul continuous_id))
  have hk : ContinuousOn (big n C) (Icc x (1:ℝ)) :=
    (psi_cont n).continuousOn.sub (shift_cont C hx)
  have hv : ContinuousOn (wave n f x) (Icc x (1:ℝ)) := H.diff_cont hx
  have hbnd (r : ℝ) (hr : r ∈ Icc x 1) : |wave n f x r| ≤ 1 :=
    H.step_zero (scale_mem hx hr).1.le (scale_mem hx hr).2
  have hcost := divide_cost hz hu hk hl.continuousOn hv hbnd
  have hC : C/x = phi n x - phi n (s*x) := by rw [he,mul_div_cancel_left₀ _ hx.ne']
  have ip : IntervalIntegrable (shift C) volume x 1 :=
    (shift_cont C hx).intervalIntegrable_of_Icc hb
  have hsum : (∫ r in x..1, big n C r) - (∫ r in x..1/s, l r) = C := by
    unfold big l
    rw [intervalIntegral.integral_sub ((psi_cont n).intervalIntegrable x 1) ip,
      scale_integral (psi n) sp,shift_integral C hx hb,psi_integral,psi_integral,hC]
    ring
  have ie : IntervalIntegrable (fun r => shift C r * wave n f x r) volume x 1 :=
    ((shift_cont C hx).mul hv).intervalIntegrable_of_Icc hb
  have is : IntervalIntegrable (fun r => psi n r * wave n f x r) volume x 1 :=
    term_int H hx le_rfl hb le_rfl
  have hval : (∫ r in x..1, big n C r * wave n f x r) -
      (∫ r in x..1/s, l r * wave n f x r) =
      part n f (s*x) - part n f x + C*row n f x 0 := by
    unfold big l
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub is ie, recover_origin H C hx hb, dilate f sp,hC]
    unfold part rem kernelTerm wave
    ring
  rw [hsum,hval] at hcost
  have hr := H.row_alpha hx (show (1:ℝ) ∈ Icc x 1 from ⟨hb,le_rfl⟩) (Nat.zero_le n)
  rw [div_one] at hr
  have hrow : |C*row n f x 0| ≤ C := by
    rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (hr.trans (alpha_bounds n 0).2)
  change |part n f (s*x) - part n f x + C*row n f x 0| ≤ variation n x s C - C at hcost
  rw [abs_le] at hcost hrow ⊢
  constructor <;> linarith only [hcost,hrow]

theorem pair_variation (H : Normalized n f)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1)
    (ha : RSite n x a) (hb : RSite n y b) :
    |f x-f y| ≤ variation n x (y/x) (x*(phi n x - phi n y)) + a + b := by
  have h₁ : 1 ≤ y/x := (one_le_div hx).mpr hxy
  have he : y/x*x=y := div_mul_cancel₀ _ hx.ne'
  have h₂ := main_bound H hx h₁ (by rwa [he])
    (show x*(phi n x - phi n y) = x*(phi n x - phi n (y/x*x)) by rw [he])
  rw [he] at h₂
  unfold part at h₂
  have h₃ := abs_le.mp (ha _ H)
  have h₄ := abs_le.mp (hb _ H)
  rw [abs_le] at h₂ ⊢
  constructor <;> linarith only [h₂,h₃,h₄]

end Whitney.Maximum.Flow

