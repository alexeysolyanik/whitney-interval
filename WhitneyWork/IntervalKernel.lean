import WhitneyLean
import WhitneyWork.IntervalRemainder

/-! The kernel for two points is integrated on its two continuous pieces.
The initial average at scale x cancels the integral of the signed kernel. -/
open scoped Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

variable {n : ℕ} {f : ℝ → ℝ} {a b s x y z C : ℝ}

def wave (n : ℕ) (f : ℝ → ℝ) (x r : ℝ) := diff n (x/r) f 0
def shift (C r : ℝ) := C/r^2
def big (n : ℕ) (C r : ℝ) := psi n r - shift C r
def small (n : ℕ) (C s r : ℝ) := big n C r - s * psi n (s*r)
def posArea (a b : ℝ) (k : ℝ → ℝ) := ∫ r in a..b, max (k r) 0

theorem shift_cont (C : ℝ) (hx : 0 < x) : ContinuousOn (shift C) (Icc x (1:ℝ)) :=
  continuousOn_const.div (continuousOn_id.pow 2)
    (fun _ hr => pow_ne_zero 2 (hx.trans_le hr.1).ne')

theorem shift_integral (C : ℝ) (hx : 0 < x) (hb : x ≤ 1) :
    (∫ r in x..1, shift C r) = C/x-C := by
  let G := fun r : ℝ => -(C/r)
  have hc : ContinuousOn G (Icc x 1) :=
    (continuousOn_const.div continuousOn_id (fun (r : ℝ) (hr : r ∈ Icc x 1) => (hx.trans_le hr.1).ne')).neg
  have hd (r : ℝ) (hr : r ∈ Ioo x 1) : HasDerivAt G (shift C r) r := by
    have e := (hx.trans hr.1).ne'
    convert ((hasDerivAt_const r C).div (hasDerivAt_id' r) e).neg using 1
    simp [shift]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hc hd
    ((shift_cont C hx).intervalIntegrable_of_Icc hb)]
  simp [G]
  ring

theorem recover_origin (H : Normalized n f) (C : ℝ) (hx : 0 < x) (hb : x ≤ 1) :
    (∫ r in x..1, shift C r * wave n f x r) =
    (C/x)*f 0 - C*row n f x 0 := by
  let G := fun r => -(C/r)*row n f (x/r) 0
  have hc : ContinuousOn G (Icc x 1) :=
    (continuousOn_const.div continuousOn_id (fun (r : ℝ) (hr : r ∈ Icc x 1) => (hx.trans_le hr.1).ne')).neg.mul
    (H.row_cont hx (Nat.zero_le n))
  have hd (r : ℝ) (hr : r ∈ Ioo x 1) :
      HasDerivAt G (shift C r * wave n f x r) r := by
    have e := (hx.trans hr.1).ne'
    convert (((hasDerivAt_const r C).div (hasDerivAt_id' r) e).neg.mul
      (H.origin_diff hx hr.1)) using 1
    simp only [shift,wave,Pi.neg_apply,Pi.div_apply]
    field_simp
    ring
  have hi := ((shift_cont C hx).mul (H.diff_cont hx)).intervalIntegrable_of_Icc
    (μ := volume) hb
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hc hd hi]
  unfold G
  rw [div_one,div_one,div_self hx.ne',H.origin_one]
  ring

theorem abs_area {k v : ℝ → ℝ} (hab : a ≤ b) (hk : ContinuousOn k (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (h : ∀ r ∈ Icc a b, |v r| ≤ 1) :
    |∫ r in a..b, k r * v r| ≤ 2*posArea a b k - ∫ r in a..b, k r := by
  have he : (∫ r in a..b, |k r|) = 2*posArea a b k - ∫ r in a..b, k r := by
    have hpos : IntervalIntegrable (fun r => max (k r) 0) volume a b :=
      (hk.sup continuousOn_const).intervalIntegrable_of_Icc hab
    unfold posArea
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hpos.const_mul 2) (hk.intervalIntegrable_of_Icc hab)]
    refine intervalIntegral.integral_congr (fun r _ => ?_)
    rcases le_total (k r) 0 with he | he
    · simp [max_eq_right he,abs_of_nonpos he]
    · rw [max_eq_left he,abs_of_nonneg he]
      ring
  rw [← he]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab ((hk.mul hv).intervalIntegrable_of_Icc hab).abs
    (hk.abs.intervalIntegrable_of_Icc hab) ?_)
  intro r hr
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h r hr)

theorem scale_integral (k : ℝ → ℝ) (hs : 0 < s) :
    (∫ r in x..1/s, s * k (s*r)) = ∫ r in s*x..1, k r := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left k hs.ne',
    smul_eq_mul,mul_inv_cancel_left₀ hs.ne',mul_div_cancel₀ _ hs.ne']

theorem dilate (f : ℝ → ℝ) (hs : 0 < s) :
    (∫ r in x..1/s, s * psi n (s*r) * wave n f x r) =
    ∫ v in s*x..1, kernelTerm n f (s*x) v := by
  rw [← scale_integral (kernelTerm n f (s*x)) hs]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp [kernelTerm,wave]
  rw [mul_div_mul_left _ _ hs.ne',mul_assoc]

theorem divide_cost {k l v : ℝ → ℝ} (ha : x ≤ z) (hb : z ≤ 1)
    (hk : ContinuousOn k (Icc x 1)) (hl : ContinuousOn l (Icc x z))
    (hv : ContinuousOn v (Icc x 1)) (h : ∀ r ∈ Icc x 1, |v r| ≤ 1) :
    |(∫ r in x..1, k r*v r) - ∫ r in x..z, l r*v r| ≤
      2*(posArea x z (fun r => k r - l r) + posArea z 1 k) -
        ((∫ r in x..1, k r) - ∫ r in x..z, l r) := by
  have hi : Icc x z ⊆ Icc x 1 := Icc_subset_Icc_right hb
  have hj : Icc z 1 ⊆ Icc x 1 := Icc_subset_Icc_left ha
  have kh := hk.mono hi
  have vh := hv.mono hi
  have kj := hk.mono hj
  have vj := hv.mono hj
  have h₁ := abs_area ha (kh.sub hl) vh (fun r hr => h r (hi hr))
  have h₂ := abs_area hb kj vj (fun r hr => h r (hj hr))
  simp only [Pi.sub_apply, sub_mul] at h₁
  have ia : IntervalIntegrable (fun r => k r*v r) volume x z :=
    (kh.mul vh).intervalIntegrable_of_Icc ha
  have ib : IntervalIntegrable (fun r => l r*v r) volume x z :=
    (hl.mul vh).intervalIntegrable_of_Icc ha
  have ic : IntervalIntegrable (fun r => k r*v r) volume z 1 :=
    (kj.mul vj).intervalIntegrable_of_Icc hb
  rw [intervalIntegral.integral_sub ia ib, intervalIntegral.integral_sub
      (kh.intervalIntegrable_of_Icc ha) (hl.intervalIntegrable_of_Icc ha)] at h₁
  rw [← intervalIntegral.integral_add_adjacent_intervals ia ic,
      ← intervalIntegral.integral_add_adjacent_intervals (kh.intervalIntegrable_of_Icc ha)
        (kj.intervalIntegrable_of_Icc hb)]
  change |_ + _ - _| ≤ 2*(posArea x z (k-l) + _) - _
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans (by linarith only [h₁,h₂])
end Whitney.Maximum.Flow

