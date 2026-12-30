import WhitneyLean
import WhitneyWork.SendovHalfLine
import WhitneyWork.SendovReduction
import WhitneyWork.KryakinSendov

/-! The pointwise interpolation error and its relation to the infimum
of the admissible constants. No asymptotic estimates are used here. -/

open scoped ENNReal Topology
open Set Polynomial Filter Whitney.Kryakin
noncomputable section
namespace Whitney.Sendov

variable {n : ℕ} {u : ℝ} {f : ℝ → ℝ}

def errorsAt (n : ℕ) (u : ℝ) : Set ℝ :=
  {z | ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ modulus n f (Icc 0 1) ≤ 1 ∧
    z = |(interp n f).eval u - f u|}

def pointError (n : ℕ) (u : ℝ) : ℝ := sSup (errorsAt n u)

theorem errorsAt_nonempty (n : ℕ) (u : ℝ) : (errorsAt n u).Nonempty :=
  ⟨_,spike 0, by unfold spike; fun_prop,spike_modulus n le_rfl,rfl⟩

theorem error_majorant (hn : 2 ≤ n) (hu : u ∈ Icc (0:ℝ) 1) :
    ∀ z ∈ errorsAt n u, z ≤ 2 + variationAtZero n u := by
  rintro _ ⟨g,hg,hω,rfl⟩
  let G := residual n g
  have H := (theorem_one (n := n) (by omega)).1.1 g hg
  rw [one_mul] at H
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |G t| ≤ 1 := by
    have h := (supDist_le_iff.mp H t ht).trans hω
    rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h
  rw [← interp_error_sub hn g (meanPoly_degree (by omega) g)]
  change |(interp n G).eval u - G u| ≤ _
  refine (abs_sub_le _ (G 0) _).trans ?_
  have h := change_at_zero hn G hb u
  linarith [(abs_sub (G 0) (G u)).trans
    (add_le_add (hb 0 (by simp)) (hb u hu))]

theorem pointError_lub (hn : 2 ≤ n) (hu : u ∈ Icc (0:ℝ) 1) :
    IsLUB (errorsAt n u) (pointError n u) :=
  isLUB_csSup (errorsAt_nonempty _ _) ⟨_,error_majorant hn hu⟩

theorem pointError_nonneg (hn : 2 ≤ n) (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ pointError n u := by
  obtain ⟨_,hz⟩ := errorsAt_nonempty n u
  have hh := (pointError_lub hn hu).1 hz
  obtain ⟨_,_,_,rfl⟩ := hz
  exact (abs_nonneg _).trans hh

theorem pointError_reflect (hn : 2 ≤ n) (hu : u ∈ Icc (0:ℝ) 1) :
    pointError n (1-u) = pointError n u := by
  suffices hh : ∀ t ∈ Icc (0:ℝ) 1, pointError n (1-t) ≤ pointError n t by
    exact le_antisymm (hh u hu) (by simpa using hh (1-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩)
  intro t ht
  apply (pointError_lub hn (show 1-t ∈ Icc (0:ℝ) 1 from
     ⟨by linarith [ht.2],by linarith [ht.1]⟩)).2
  rintro _ ⟨g,hg,hw,rfl⟩
  apply (pointError_lub hn ht).1
  refine ⟨fun v => g (1-v),hg.comp (by fun_prop)
    (fun x hx => ⟨by linarith [hx.2],by linarith [hx.1]⟩),?_,?_⟩
  · have hm : Icc (0:ℝ) 1 ⊆ (fun v => (-1:ℝ)*v+1) ⁻¹' Icc (0:ℝ) 1 :=
      fun x hx => ⟨by linarith [hx.2],by linarith [hx.1]⟩
    simp_rw [show (fun v => g (1-v)) = fun v => g ((-1)*v+1) by funext v; congr 1; ring]
    exact (modulus_mono hm).trans ((modulus_comp_affine (by norm_num : (-1:ℝ) ≠ 0) 1).le.trans hw)
  · obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [reflected_interp (by omega),eval_comp,eval_sub,eval_one,eval_X]

/-- Passing from the real unit ball to the original homogeneous inequality,
also for zero modulus. -/
theorem admissible_of_pointwise {B : ℝ} (hB : 0 < B)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ errorsAt n x, z ≤ B) :
    IsInterpolationBound n (ENNReal.ofReal B) := by
  intro g hg
  have hω : modulus n g (Icc 0 1) ≠ ⊤ := by
    obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hg.abs
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (modulus_le_of_abs_le (M := |g a|) (fun _ hx => ha hx))
  let w := (modulus n g (Icc 0 1)).toReal
  have hw : 0 ≤ w := ENNReal.toReal_nonneg
  have hw' : ENNReal.ofReal w = modulus n g (Icc 0 1) := ENNReal.ofReal_toReal hω
  refine supDist_le_iff.mpr fun x hx => ?_
  rw [Real.eNorm_eq_ofReal_abs,abs_sub_comm,← hw',← ENNReal.ofReal_mul hB.le]
  apply ENNReal.ofReal_le_ofReal
  by_contra! h
  let e := |(interp n g).eval x - g x|
  have h' : w < e/B := (lt_div_iff₀ hB).mpr (by rw [mul_comm];exact h)
  let v := (w+e/B)/2
  have hv : w < v := by unfold v;linarith
  have hv0 : 0 < v := hw.trans_lt hv
  have ha : modulus n (fun t => v⁻¹*g t) (Icc 0 1) ≤ 1 := by
    rw [modulus_const_mul,Real.eNorm_eq_ofReal_abs,← hw',
      ← ENNReal.ofReal_mul (abs_nonneg _),abs_of_pos (by positivity)]
    exact (ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ hv0).mpr (by simpa using hv.le))).trans
      ENNReal.ofReal_one.le
  have hd := hb x hx _ ⟨fun t => v⁻¹*g t,continuousOn_const.mul hg,ha,rfl⟩
  rw [interp_scale,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < v⁻¹)] at hd
  have hl : e/B ≤ v := (div_le_iff₀ hB).mpr ((inv_mul_le_iff₀ hv0).mp hd)
  unfold v at hl
  linarith

/-- Only notation for the infimum and its real value. -/
abbrev Wprime (n : ℕ) := sInf {K | IsInterpolationBound n K}
abbrev interpolation (n : ℕ) := (Wprime n).toReal

theorem interpolation_finite (hn : 2 ≤ n) : Wprime n ≠ ⊤ := by
  have hc : Continuous (variationAtZero n) := by
    unfold variationAtZero
    fun_prop
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  have h : IsInterpolationBound n (ENNReal.ofReal (2 + |variationAtZero n a|)) :=
    admissible_of_pointwise (by positivity) fun x hx z hz =>
      (error_majorant hn hx z hz).trans (add_le_add_right ((ha hx).trans (le_abs_self _)) _)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sInf_le h)

theorem pointError_le (hn : 2 ≤ n) (hu : u ∈ Icc (0:ℝ) 1) :
    pointError n u ≤ interpolation n := by
  apply (pointError_lub hn hu).2
  rintro _ ⟨g,hg,hω,rfl⟩
  apply (ENNReal.ofReal_le_iff_le_toReal (interpolation_finite hn)).mp
  apply le_sInf
  intro K hK
  have h := (supDist_le_iff.mp (hK g hg) u hu).trans (mul_le_mul_right hω K)
  rwa [Real.eNorm_eq_ofReal_abs,abs_sub_comm,mul_one] at h

theorem interpolation_le (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B)
    (hb : ∀ x ∈ Ioo (0:ℝ) 1, pointError n x ≤ B) :
    interpolation n ≤ B := by
  apply ENNReal.toReal_le_of_le_ofReal hB.le
  apply sInf_le
  change IsInterpolationBound n (ENNReal.ofReal B)
  apply admissible_of_pointwise hB
  rintro t ht _ ⟨g,hg,hω,rfl⟩
  have hz (j : ℕ) (hj : j < n) (he : node (n-1) j = t) :
      |(interp n g).eval t - g t| ≤ B := by
    rw [← he,interp_at hn g hj,sub_self,abs_zero]
    exact hB.le
  rcases ht.1.eq_or_lt with h|h
  · exact hz 0 (by omega) (by simp [node,← h])
  rcases ht.2.eq_or_lt with h'|h'
  · have hs : (n:ℝ)-1 ≠ 0 := by
      have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact hz (n-1) (by omega) (by simp [node,h',Nat.cast_sub (show 1 ≤ n by omega), div_self hs])
  exact ((pointError_lub hn ht).1 (show _ ∈ errorsAt n t from ⟨g,hg,hω,rfl⟩)).trans
    (hb t ⟨h,h'⟩)

theorem pointError_sup (hn : 2 ≤ n) :
    IsLUB (pointError n '' Ioo 0 1) (interpolation n) := by
  constructor
  · rintro _ ⟨t,ht,rfl⟩
    exact pointError_le hn (Ioo_subset_Icc_self ht)
  · intro B hB
    have hu : ∀ t ∈ Ioo (0:ℝ) 1, pointError n t ≤ B := fun t ht => hB ⟨t,ht,rfl⟩
    have hp : 0 ≤ B := (pointError_nonneg hn (u := 1/2) (by norm_num)).trans
      (hu _ (by norm_num))
    by_contra! h
    have h' : B < interpolation n := h
    have hb := interpolation_le hn (B := (interpolation n+B)/2) (by linarith)
      (fun t ht => (hu t ht).trans (by linarith))
    linarith

theorem half_le_interpolation (hn : 2 ≤ n) :
    2*(WStar n).toReal ≤ interpolation n := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (interpolation_finite hn) (twice_star_le hn)

end Whitney.Sendov
