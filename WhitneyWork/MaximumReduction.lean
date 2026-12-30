import WhitneyLean
import WhitneyWork.MaximumJoin
import WhitneyWork.KryakinAllOrders
import WhitneyWork.MaximumSmall

/-! Reduction of the maximum to a single oscillation estimate on the first cell.
The predicate is explicitly an input in this file. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum


variable {n : ℕ} {f : ℝ → ℝ}

/-- The order on the two arguments is immaterial for the oscillation. -/
def FirstCell (n : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, Normalized n g → (∀ t ∈ Icc (0:ℝ) n, |g t| ≤ 1) →
    ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, g x - g y ≤ 2*radius n

theorem centre (hn : 9 ≤ n) (ho : FirstCell n) (H : Normalized n f)
    (hu : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) :
    ∃ a : ℝ, |a| ≤ 903/2500 ∧ ∀ x ∈ Icc (0:ℝ) 1, |f x-a| ≤ radius n := by
  have hn' : 9 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi : Icc (0:ℝ) 1 ⊆ Icc (0:ℝ) n := Icc_subset_Icc le_rfl (by linarith)
  obtain ⟨p,hp,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (H.cont.mono hi)
  have he : 6388/10000 ≤ radius n := by unfold radius; split <;> norm_num
  have hM := (abs_le.mp (hu p (hi hp))).2
  refine ⟨max (-(903/2500)) (f p-radius n),abs_le.mpr ⟨le_max_left _ _,
    max_le (by norm_num) (by linarith)⟩,?_⟩
  intro x hx
  have hL := (abs_le.mp (hu x (hi hx))).1
  have hw : f x ≤ f p := hm hx
  apply abs_le.mpr
  constructor
  · have hh : max (-(903/2500)) (f p-radius n) ≤ f x+radius n :=
      max_le (by linarith) (by linarith [ho f H hu p hp x hx])
    linarith
  · linarith [le_max_right (-(903/2500)) (f p-radius n)]

theorem approximation (hn : 9 ≤ n) (ho : FirstCell n) (H : Normalized n f)
    (hu : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) :
    ∃ Q : ℝ[X], Q.natDegree ≤ 7 ∧ ∀ x ∈ Icc (0:ℝ) 1,
      |f (n*x) - Q.eval x| ≤ 642124/1000000 := by
  obtain ⟨a,ha,hl⟩ := centre hn ho H hu
  obtain ⟨b,hb,hr⟩ := centre hn ho H.reflect (fun x hx =>
    hu _ ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩)
  refine ⟨joiner a b,joiner_degree _ _,?_⟩
  intro x hx
  by_cases h : n*x ≤ 1
  · exact joiner_at hn ha hb hx h (hl _ ⟨mul_nonneg (by positivity) hx.1,h⟩)
  by_cases h' : (n:ℝ)*(1-x) ≤ 1
  · rw [← joiner_flip]
    have h₀ := sub_nonneg.mpr hx.2
    have hh := hr _ ⟨mul_nonneg (by positivity : 0 ≤ (n:ℝ)) h₀,h'⟩
    simp only [show (n:ℝ)-n*(1-x) = n*x by ring] at hh
    exact joiner_at hn hb ha ⟨h₀,sub_le_self _ hx.1⟩ h' hh
  have h₁ := inside hn H (x := n*x) (le_of_not_ge h) (by linarith)
  exact (abs_sub _ _).trans (by linarith [joiner_bound ha hb hx])

theorem upper_of_firstCell (hn : 9 ≤ n) (ho : FirstCell n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  have hp : 0 < n := by omega
  apply whitneyConst_le
  intro f hf hw
  have hsup := (theorem_one_v5 hp).1.1 f hf
  rw [one_mul] at hsup
  by_cases hz : modulus n f (Icc 0 1) = 0
  · refine (bestApprox_le (meanPoly_degree hp f)).trans (hsup.trans ?_)
    rw [hz,mul_zero]
  let w := (modulus n f (Icc 0 1)).toReal
  have hw' : 0 < w := ENNReal.toReal_pos hz hw
  have he : ENNReal.ofReal w = modulus n f (Icc 0 1) := ENNReal.ofReal_toReal hw
  let g := fun t => w⁻¹ * residual n f (t/n)
  have H : Normalized n g := by
    refine ⟨dilate_residual hp hf _,?_⟩
    unfold g
    rw [dilate_modulus hp,← he,abs_of_pos (inv_pos.mpr hw'),← ENNReal.ofReal_mul
      (inv_nonneg.mpr hw'.le),inv_mul_cancel₀ hw'.ne',ENNReal.ofReal_one]
  have hu : ∀ t ∈ Icc (0:ℝ) n, |g t| ≤ 1 := by
    intro t ht
    have hh := supDist_le_iff.mp hsup _ (dilate_mem hp ht)
    rw [Real.eNorm_eq_ofReal_abs] at hh
    unfold g
    rw [abs_mul,abs_of_pos (inv_pos.mpr hw'),inv_mul_le_iff₀ hw',mul_one]
    exact (ENNReal.ofReal_le_iff_le_toReal hw).mp hh
  obtain ⟨Q,hQ,herr⟩ := approximation hn ho H hu
  have hd : (meanPoly n f + C w * Q).degree < (n : WithBot ℕ) := by
    refine (degree_add_le _ _).trans_lt (max_lt (meanPoly_degree hp f) ?_)
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (((natDegree_C_mul_le w Q).trans hQ).trans_lt (show 7 < n by omega)))
  refine (bestApprox_le hd).trans (supDist_le_iff.mpr fun x hx => ?_)
  have ht := herr x hx
  unfold g at ht
  rw [mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)] at ht
  rw [Real.eNorm_eq_ofReal_abs,← he,← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have ha := mul_le_mul_of_nonneg_left ht hw'.le
  rw [← abs_of_pos hw',← abs_mul,abs_of_pos hw',mul_sub,mul_inv_cancel_left₀ hw'.ne'] at ha
  rw [eval_add,eval_mul,eval_C,← sub_sub]
  rw [mul_comm (642124/1000000:ℝ)]
  exact ha

theorem max_of_firstCell (h : ∀ k : ℕ, 9 ≤ k → FirstCell k) (hn : 0 < n) :
    W n ≤ W 3 ∧ (n ≠ 3 → W n < W 3) := by
  rcases le_or_gt n 8 with hu|hu
  · exact ⟨through_eight hn hu,through_eight_strict hn hu⟩
  have ht := compare (upper_of_firstCell hu (h n hu))
  exact ⟨ht.le,fun _ => ht⟩

end Whitney.Maximum
