import WhitneyLean
import WhitneyWork.IntervalPeakKernel

/-! Uniform lower bound on the constant subtracted from the two kernels. -/
open Set Polynomial Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

open Shift
variable {n : ℕ} {u v x y Y l d t : ℝ}

theorem phi_rise (hv : v < 1) (he : v*totalPole (support n) v ≤ 1) :
    MonotoneOn (fun x => x*phi n x) (Icc 0 v) := by
  let V := fun x => x*phi n x
  let D := fun x => phi n x*(1-x*totalPole (support n) x)
  have hc : Continuous V := continuous_id.mul (phi_smooth n).continuous
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl|h
  · exact le_rfl
  have hd (z : ℝ) (hz : z ∈ Ioo a b) : HasDerivAt V (D z) z := by
    convert (hasDerivAt_id' z).fun_mul (phi_deriv n z) using 1
    · unfold D
      rw [phi_poles (hz.2.trans_le hb.2 |>.trans hv)]
      ring
  obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope V D h hc.continuousOn hd
  have ht := hz.2.le.trans hb.2
  have hn : 0 ≤ totalPole (support n) v := Finset.sum_nonneg fun _ hi => (poles_pos hi hv).le
  have hup := (mul_le_mul_of_nonneg_left (tot_mono (n := n) ht hv)
    (ha.1.trans hz.1.le)).trans ((mul_le_mul_of_nonneg_right ht hn).trans he)
  have hp : 0 ≤ D z := mul_nonneg (omitted_nonneg _ _ (ht.trans hv.le)) (sub_nonneg.mpr hup)
  rw [eq_div_iff (sub_pos.mpr h).ne'] at eq
  exact sub_nonneg.mp (eq ▸ mul_nonneg hp (sub_nonneg.mpr hab) : 0 ≤ V b - V a)

theorem one_factor (hn : 9 ≤ n) {i : ℕ} (hi : i ∈ support n)
    (_hu : 0 ≤ u) (hs : u ≤ x) (hx : x ≤ 1) (hl : 0 ≤ l) (ht : l ≤ t) :
    (1-(x+h n x*t)/i)*(1-u/i) ≤ (1-(u+h n u*l)/i)*(1-x/i) := by
  obtain ⟨hi₀,hi₁⟩ := on_grid hi
  have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hn₁ : 0 < (n:ℝ) := by linarith
  have hi₂ : 0 < (i:ℝ) := by linarith
  have hh : 0 ≤ h n x :=
    sub_nonneg.mpr ((div_le_one hn₁).mpr (hx.trans hn₀))
  have hg : x+h n x*l ≤ x+h n x*t := by linarith only [mul_le_mul_of_nonneg_left ht hh]
  have hl' : 0 ≤ 1-u/i := sub_nonneg.mpr ((div_le_one hi₂).mpr (hs.trans (hx.trans hi₀)))
  refine le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (div_le_div_of_nonneg_right hg hi₂.le) 1) hl') ?_
  unfold h
  field_simp
  linarith only [mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hs)) (sub_nonneg.mpr hi₁)]

theorem phi_cross (hn : 9 ≤ n) (hu : 0 ≤ u) (hs : u ≤ x) (hx : x ≤ 1)
    (hl : 0 ≤ l) (ht : l ≤ t) (hy : x+h n x*t ≤ 1) :
    phi n (x+h n x*t)*phi n u ≤ phi n (u+h n u*l)*phi n x := by
  unfold phi omitted
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ ?_ fun i hi => one_factor hn hi hu hs hx hl ht
  intro i hi
  have hip := (mem_indices.mp (Finset.mem_of_mem_erase hi)).1
  exact mul_nonneg (unit_factor_nonneg hy hip) (unit_factor_nonneg (hs.trans hx) hip)

theorem phi_mass (hn : 9 ≤ n) (hu : 0 < u) (hs : u ≤ x) (hx : x ≤ v)
    (hv : v < 1) (he : v*totalPole (support n) v ≤ 1)
    (hl : 0 ≤ l) (ht : l ≤ t) (hy : x+h n x*t ≤ 1) :
    u*(phi n u - phi n (u+h n u*l)) ≤ x*(phi n x - phi n (x+h n x*t)) := by
  have hx' := hu.le.trans hs
  have cross := phi_cross hn hu.le hs (hx.trans hv.le) hl ht hy
  have up := phi_rise hv he (show u ∈ Icc (0:ℝ) v from ⟨hu.le,hs.trans hx⟩)
    (show x ∈ Icc (0:ℝ) v from ⟨hx',hx⟩) hs
  have hh : 0 ≤ h n x :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by
      have : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      linarith) (Nat.cast_nonneg _))
  have ha := phi_decrease n (le_add_of_nonneg_right (mul_nonneg hh (hl.trans ht))) hy
  have hp : 0 < phi n x := by
    unfold phi omitted
    refine Finset.prod_pos fun i hi => ?_
    have hi' := (on_grid (n := n) hi).1
    exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (i:ℝ))).mpr (hx.trans_lt (hv.trans_le hi')))
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left cross hu.le,
    mul_le_mul_of_nonneg_right up (sub_nonneg.mpr ha)]

theorem cutoff_order (hn : 9 ≤ n) (_hu : 0 ≤ u) (hs : u ≤ x) (hx : x ≤ 1)
    (hl : l ≤ t) (ht : t ≤ 1) :
    u+h n u*l ≤ x+h n x*t := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ha : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have h₁ : 0 ≤ h n u := sub_nonneg.mpr ((div_le_one hn').mpr (by linarith))
  have h₂ : 0 ≤ h n t := sub_nonneg.mpr ((div_le_one hn').mpr (by linarith))
  rw [show x+h n x*t = u+h n u*t+(x-u)*h n t by unfold h;ring]
  linarith only [mul_nonneg (sub_nonneg.mpr hs) h₂,mul_le_mul_of_nonneg_left hl h₁]

end Whitney.Maximum.Flow
