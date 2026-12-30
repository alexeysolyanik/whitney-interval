import WhitneyLean
import WhitneyWork.SendovInterpolation

/-! Whitney's shrinking argument for the lower bound on the interpolation
constant. The input function on the half-line need not be bounded. -/

open scoped ENNReal Topology
open Set Polynomial Filter Whitney.Kryakin
noncomputable section
namespace Whitney.Sendov

variable {n : ℕ} {K : ℝ≥0∞} {F : ℝ → ℝ}

/-- The sum of the changes of the Lagrange coefficients controls the
change of the interpolant, uniformly over bounded nodal values. -/
def variationAtZero (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n,
    |(Lagrange.basis (Finset.range n) (node (n-1)) j).eval u -
     (Lagrange.basis (Finset.range n) (node (n-1)) j).eval 0|

theorem change_at_zero (hn : 2 ≤ n) (g : ℝ → ℝ) {M : ℝ}
    (hg : ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ M) (u : ℝ) :
    |(interp n g).eval u - g 0| ≤ M * variationAtZero n u := by
  have he : (interp n g).eval 0 = g 0 := by
    simpa [node] using interp_at hn g (j := 0) (by omega)
  rw [← he]
  simp only [interp,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,
    ← Finset.sum_sub_distrib,variationAtZero,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hg _ (node_mem (by
    have := Finset.mem_range.mp hj
    omega))) (abs_nonneg _)

/-- We are free to choose both endpoints of the drop. -/
theorem bounded_drop (hn : 2 ≤ n) (hK : IsInterpolationBound n K) (hk : K ≠ ⊤)
    (hc : ContinuousOn F (Ici 0)) {M : ℝ} (hb : ∀ t ∈ Ici (0:ℝ), |F t| ≤ M)
    (hw : modulus n F (Ici 0) ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    |F b - F a| ≤ (K * modulus n F (Ici 0)).toReal := by
  let c := (K * modulus n F (Ici 0)).toReal
  have hv : Continuous (fun u => c + M * variationAtZero n u) := by
    unfold variationAtZero
    fun_prop
  have ht := hv.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have gz : variationAtZero n 0 = 0 := by simp [variationAtZero]
  change Tendsto _ _ (𝓝 (c + M * variationAtZero n 0)) at ht
  rw [gz,mul_zero,add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with u hu
  let r := (b-a)/u
  have hr : 0 < r := div_pos (sub_pos.mpr hab) hu.1
  let g := fun t => F (r*t+a)
  have he : g u = F b := by
    simp [g,r,div_mul_cancel₀ _ hu.1.ne']
  have he0 : g 0 = F a := by simp [g]
  have hm : MapsTo (fun t => r*t+a) (Icc 0 1) (Ici 0) :=
    fun t h => add_nonneg (mul_nonneg hr.le h.1) ha
  have hg : ContinuousOn g (Icc 0 1) := hc.comp (by fun_prop) hm
  have hwg : modulus n g (Icc 0 1) ≤ modulus n F (Ici 0) := by
    refine (modulus_mono (n := n) (f := g) (J := (fun t => r*t+a) ⁻¹' Ici 0) (fun _ hx => hm hx)).trans ?_
    exact (modulus_comp_affine hr.ne' a).le
  have h := (supDist_le_iff.mp (hK g hg) u ⟨hu.1.le,hu.2⟩).trans
    (mul_le_mul_right hwg K)
  rw [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.mul_ne_top hk hw)] at h
  rw [← he, ← he0]
  exact (abs_sub_le _ ((interp n g).eval u) _).trans
    (add_le_add h (change_at_zero hn g (fun t ht => hb _ (hm ht)) u))

/-- Center the range of a bounded residual and remove the preliminary
approximating polynomial by invariance of the best error. -/
theorem half_admissible (hn : 2 ≤ n) (hK : IsInterpolationBound n K) (hk : K ≠ ⊤) :
    IsWhitneyBound n (Ici 0) (K/2) := by
  intro f hf hw
  have hs : WStar n ≠ ⊤ :=
    ne_top_of_le_ne_top hk ((WStar_le_W n).trans (W_le_of_interpolation hn hK))
  have hfin : bestApprox n f (Ici 0) < ⊤ :=
    lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (ENNReal.mul_ne_top hs hw)
      (isWhitneyBound_whitneyConst hs f hf hw))
  unfold bestApprox at hfin
  obtain ⟨P,hP⟩ := iInf_lt_iff.mp hfin
  obtain ⟨hp,hd⟩ := iInf_lt_iff.mp hP
  let g := fun t => f t - P.eval t
  let M := (supDist f (fun t => P.eval t) (Ici 0)).toReal
  let c := (K * modulus n f (Ici 0)).toReal
  have hb (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : |g t| ≤ M := by
    have h := le_supDist (f := f) (g := fun t => P.eval t) ht
    rwa [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_le_iff_le_toReal hd.ne] at h
  have hc : ContinuousOn g (Ici 0) := hf.sub P.continuous.continuousOn
  have hω : modulus n g (Ici 0) = modulus n f (Ici 0) := modulus_sub_polynomial hp
  have hdiff (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : |g b - g a| ≤ c := by
    have h := bounded_drop hn hK hk hc hb (hω ▸ hw) ha hab
    rwa [hω] at h
  let S := g '' Ici 0
  have hne : S.Nonempty := ⟨_,0,mem_Ici.mpr le_rfl,rfl⟩
  have hbd : BddAbove S := ⟨M, by
    rintro _ ⟨t,ht,rfl⟩
    exact (le_abs_self _).trans (hb t ht)⟩
  rw [← bestApprox_sub_polynomial hp]
  refine (bestApprox_le (P := C (sSup S - c/2))
    (degree_C_le.trans_lt (by exact_mod_cast (show 0 < n by omega)))).trans ?_
  refine supDist_le_iff.mpr fun t ht => ?_
  have hstep : sSup S ≤ g t + c := by
    apply csSup_le hne
    rintro _ ⟨a,ha,rfl⟩
    rcases lt_trichotomy t a with h|h|h
    · linarith [(abs_le.mp (hdiff t a ht h)).2]
    · subst a;exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    · linarith [(abs_le.mp (hdiff a t ha h)).1]
  have htop : g t ≤ sSup S := le_csSup hbd ⟨_,ht,rfl⟩
  rw [Real.eNorm_eq_ofReal_abs,eval_C]
  have h : |g t - (sSup S - c/2)| ≤ c/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  unfold c
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal
    (ENNReal.mul_ne_top hk hw), ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  norm_num [mul_assoc]

theorem twice_star_le (hn : 2 ≤ n) :
    2 * WStar n ≤ sInf {K | IsInterpolationBound n K} := by
  refine le_sInf fun K hK => ?_
  by_cases hk : K = ⊤
  · rw [hk]; exact le_top
  have hs : WStar n ≤ K/2 := whitneyConst_le (half_admissible hn hK hk)
  rw [mul_comm]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mp hs

end Whitney.Sendov
