import WhitneyLean
import WhitneyWork.KryakinOrders

/-! The maximum among Whitney constants on an interval, V7, §1 and §17.
The first two orders and the passage from a bounded test function on the
half-line to the ordinary Whitney constant. -/
open scoped ENNReal
open Set Polynomial Filter
noncomputable section
namespace Whitney.Maximum

theorem two_contacts {f : ℝ → ℝ} {a w x y z : ℝ}
    (hw : ∀ t h : ℝ, (∀ j : ℕ, j ≤ 2 → t + j*h ∈ Icc (0:ℝ) 1) → |diff 2 h f t| ≤ w)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ a)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ 1)
    (he : (f x = a ∧ f y = -a ∧ f z = a) ∨ (f x = -a ∧ f y = a ∧ f z = -a)) :
    2*a ≤ w := by
  have aux (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) (hm : u+v=2*y) (huv : u ≤ v) :
      |f u - 2*f y + f v| ≤ w := by
    have h := hw u (y-u) (by intro j hj; interval_cases j <;> norm_num <;> constructor <;> linarith)
    rwa [Kryakin.diff_two_at, show u+(y-u)=y by ring, show u+2*(y-u)=v by linarith] at h
  rcases le_total (2*y) (x+z) with h|h
  · have hb := abs_le.mp (hf (2*y-x) ⟨by linarith, by linarith⟩)
    have hd := abs_le.mp (aux x (2*y-x) hx (by linarith) (by ring) (by linarith))
    rcases he with ⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩ <;> linarith
  · have hb := abs_le.mp (hf (2*y-z) ⟨by linarith, by linarith⟩)
    have hd := abs_le.mp (aux (2*y-z) z (by linarith) hz (by ring) (by linarith))
    rcases he with ⟨_,h₂,h₃⟩|⟨_,h₂,h₃⟩ <;> linarith

theorem W_two_le : W 2 ≤ ENNReal.ofReal (1/2) := by
  apply whitneyConst_le
  intro f hf hw
  obtain ⟨P,hP,hE,hPa,hbest⟩ := exists_best_polynomial 2 hf
  let a := (bestApprox 2 f (Icc 0 1)).toReal
  let w := (modulus 2 f (Icc 0 1)).toReal
  let g := fun t => f t - P.eval t
  have hd : ∀ t h : ℝ, (∀ j : ℕ, j ≤ 2 → t + j*h ∈ Icc (0:ℝ) 1) → |diff 2 h g t| ≤ w := by
    intro t h ht
    dsimp [g]
    rw [diff_sub_polynomial _ _ _ _ hP]
    exact (ENNReal.ofReal_le_iff_le_toReal hw).mp
      ((Real.eNorm_eq_ofReal_abs _).symm.le.trans (le_modulus ht))
  have ha : 2*a ≤ w := by
    by_cases h : 0 < a
    · rcases alternation isCompact_Icc (by norm_num) hf hP h (l := -1)
        (fun _ hx => by linarith [hx.1]) hPa hbest with H | H
      · obtain ⟨x,hx,_,y,hy,hxy,z,hz,hyz,_⟩ := H
        exact two_contacts hd hPa hx.1.1 hxy hyz hz.1.2 (.inl ⟨hx.2,hy.2,hz.2⟩)
      · obtain ⟨x,hx,_,y,hy,hxy,z,hz,hyz,_⟩ := H
        exact two_contacts hd hPa hx.1.1 hxy hyz hz.1.2 (.inr ⟨hx.2,hy.2,hz.2⟩)
    · exact le_trans (by linarith : 2*a ≤ 0) ENNReal.toReal_nonneg
  have hl := ENNReal.ofReal_le_ofReal (show a ≤ 1/2*w by linarith)
  rwa [ENNReal.ofReal_mul (by norm_num), show a = _ from rfl, ENNReal.ofReal_toReal hE,
    ENNReal.ofReal_toReal hw] at hl

/-- A polynomial at finite uniform distance from a bounded function on
the half-line has degree at most zero. -/
theorem constant_poly {P : ℝ[X]} {f : ℝ → ℝ} {M : ℝ}
    (hb : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M)
    (he : supDist f (fun t => P.eval t) (Ici 0) ≠ ⊤) :
    P = C (P.coeff 0) := by
  apply eq_C_of_degree_le_zero
  by_contra! h
  let E := (supDist f (fun t => P.eval t) (Ici 0)).toReal
  have ht := P.tendsto_norm_atTop h (z := fun x : ℝ => x) tendsto_norm_atTop_atTop
  obtain ⟨t, h₁, h₂⟩ := ((ht.eventually (eventually_gt_atTop (M+E))).and
    (eventually_ge_atTop (0:ℝ))).exists
  have hv := le_supDist (f := f) (g := fun t => P.eval t) (mem_Ici.mpr h₂)
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal he] at hv
  change M+E < ‖P.eval t‖ at h₁
  rw [Real.norm_eq_abs] at h₁
  have hc : |P.eval t| ≤ M + E := by
    rw [show P.eval t = f t - (f t - P.eval t) by ring]
    exact (abs_sub _ _).trans (add_le_add (hb _ h₂) hv)
  exact h₁.not_ge hc

theorem bounded_test {n : ℕ} {f : ℝ → ℝ} {M x y B : ℝ} (hB : 0 < B)
    (hf : ContinuousOn f (Ici 0)) (hb : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M)
    (hw : modulus n f (Ici 0) ≤ ENNReal.ofReal B) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal ((f x - f y)/(2*B)) ≤ WStar n := by
  refine le_whitneyConst fun K hK => ?_
  by_cases hk : K = ⊤
  · rw [hk]; exact le_top
  have he : ENNReal.ofReal ((f x - f y)/2) ≤ bestApprox n f (Ici 0) := by
    apply le_bestApprox_iff.mpr
    intro P _
    by_cases ht : supDist f (fun t => P.eval t) (Ici 0) = ⊤
    · rw [ht]; exact le_top
    have h₁ := le_supDist (f := f) (g := fun t => P.eval t) (mem_Ici.mpr hx)
    have h₂ := le_supDist (f := f) (g := fun t => P.eval t) (mem_Ici.mpr hy)
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal ht] at h₁ h₂
    rw [ENNReal.ofReal_le_iff_le_toReal ht]
    have eq : P.eval x = P.eval y := by rw [constant_poly (P := P) hb ht,eval_C,eval_C]
    linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
  have h := he.trans ((hK f hf (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw)).trans
    (mul_le_mul_right hw K))
  rw [← ENNReal.ofReal_toReal hk, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hB.le)] at h
  rw [ENNReal.ofReal_le_iff_le_toReal hk, div_le_iff₀ (by positivity)]
  linarith

end Whitney.Maximum
