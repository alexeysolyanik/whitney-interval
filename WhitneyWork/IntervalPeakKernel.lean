import WhitneyLean
import WhitneyWork.IntervalPoles

/-! The sign of the derivative of z F(z) can change only from positive
to negative. This gives monotonicity of the positive part even when the
untruncated integrand is not monotone in the ratio of the two arguments. -/
open Set Polynomial Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

variable {n : ℕ} {a b c s L r A B : ℝ}

def weightF (n : ℕ) (x : ℝ) := x*psi n x
def wDeriv (n : ℕ) (x : ℝ) := psi n x*(1-x*hazard (support n) x)

theorem weight_deriv (hn : 9 ≤ n) (ha : a < 1) :
    HasDerivAt (weightF n) (wDeriv n a) a := by
  convert (hasDerivAt_id' a).fun_mul (psi_derivative hn ha) using 1
  · rfl
  · unfold wDeriv;ring

theorem weight_decrease (hn : 9 ≤ n) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) (e : weightF n b < weightF n a) :
    weightF n c ≤ weightF n b := by
  have he : a < b := hab.lt_of_ne (by intro h; rw [h] at e; exact (lt_irrefl _) e)
  rcases hbc.eq_or_lt with rfl|hbc
  · exact le_rfl
  have hd : Continuous (weightF n) := continuous_id.mul (psi_cont n)
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_slope (weightF n) (wDeriv n) he hd.continuousOn
    (fun z hz => weight_deriv hn (hz.2.trans_le (hbc.le.trans hc)))
  obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope (weightF n) (wDeriv n) hbc hd.continuousOn
    (fun z hz => weight_deriv hn (hz.2.trans_le hc))
  have hxy := hx.2.le.trans hy.1.le
  have hx0 := ha.trans hx.1.le
  have hy1 := hy.2.trans_le hc
  have hx1 := hxy.trans_lt hy1
  have hm : 1-x*hazard (support n) x ≤ 0 := by
    have hu : wDeriv n x < 0 := ex.symm ▸ (div_neg_of_neg_of_pos (sub_neg.mpr e) (sub_pos.mpr he))
    exact le_of_not_gt fun h => hu.not_ge (mul_nonneg (psi_nonneg n hx1.le) h.le)
  have he' := mul_le_mul hxy (hazard_mono hn hxy hy1) (hazard_nonneg hn hx1)
    (hx0.trans hxy)
  have hf : wDeriv n y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (psi_nonneg n hy1.le) (by linarith only [hm,he'])
  rw [eq_div_iff (sub_pos.mpr hbc).ne'] at ey
  exact sub_nonpos.mp (ey ▸ mul_nonpos_of_nonpos_of_nonneg hf (sub_nonneg.mpr hbc.le) :
    weightF n c - weightF n b ≤ 0)

theorem small_to_small (hn : 9 ≤ n) (hr : 0 < r)
    (ha : 0 ≤ A) (hab : A ≤ B) (hs : 1 ≤ s) (hL : s ≤ L) (hend : L*r ≤ 1) :
    max (small n B s r) 0 ≤ max (small n A L r) 0 := by
  have hu : shift A r ≤ shift B r := div_le_div_of_nonneg_right hab (sq_nonneg _)
  have hz : 0 ≤ shift A r := div_nonneg ha (sq_nonneg _)
  apply max_le _ (le_max_right _ _)
  rcases le_or_gt (weightF n r) (weightF n (s*r)) with e|e
  · have h : psi n r ≤ s*psi n (s*r) := by
      unfold weightF at e
      apply le_of_mul_le_mul_right _ hr
      linarith only [e]
    exact le_trans (by unfold small big;linarith only [h,hz,hu]) (le_max_right _ _)
  · have hc := weight_decrease hn hr.le (le_mul_of_one_le_left hr.le hs)
      (mul_le_mul_of_nonneg_right hL hr.le) hend e
    have he : L*psi n (L*r) ≤ s*psi n (s*r) := by
      apply le_of_mul_le_mul_right _ hr
      unfold weightF at hc
      linarith only [hc]
    exact le_trans (by unfold small big; linarith only [he,hu]) (le_max_left _ _)

theorem small_to_big (n : ℕ) (hab : A ≤ B) (hs : 0 ≤ s) (hend : s*r ≤ 1) :
    max (small n B s r) 0 ≤ max (big n A r) 0 := by
  have he : shift A r ≤ shift B r := div_le_div_of_nonneg_right hab (sq_nonneg _)
  apply max_le_max _ le_rfl
  unfold small big
  linarith only [he,mul_nonneg hs (psi_nonneg n hend)]

end Whitney.Maximum.Flow
