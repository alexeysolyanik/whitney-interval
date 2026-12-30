import WhitneyLean
import WhitneyWork.SendovStrip
import WhitneyWork.SendovMiddle

/-!
The precise remaining inputs for orders n = N+1 ≥ 4. All calculations
with the residual on [0,n] are stated for Kryakin.Normalized. We prove
the reduction, including reflection and the case of zero modulus.
-/

open scoped ENNReal
open Set Polynomial Whitney.Kryakin
noncomputable section
namespace Whitney.Sendov

variable {N : ℕ} {g : ℝ → ℝ} {y : ℝ}

theorem reflected_interp (hN : 0 < N) (g : ℝ → ℝ) :
    interp (N+1) (fun u => g (1-u)) = (interp (N+1) g).comp (1-X) := by
  let P := interp (N+1) g
  have hn : P.natDegree < N+1 := by
    by_cases hz : P = 0
    · simp [hz]
    exact (natDegree_lt_iff_degree_lt hz).mpr (interp_degree (by omega) g)
  have hc : (P.comp (1-X)).degree < (↑(Finset.range (N+1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    by_cases hz : P.comp (1-X) = 0
    · simp [hz]
    apply (natDegree_lt_iff_degree_lt hz).mp
    rw [natDegree_comp]
    have h1 : (1-X:ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    exact lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left P.natDegree h1) hn
  change _ = P.comp (1-X)
  rw [Lagrange.eq_interpolate (node_injective hN).injOn hc]
  simp only [interp,Nat.add_sub_cancel,Lagrange.interpolate_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : 1-node N j = node N (N-j) := by
    unfold node
    rw [Nat.cast_sub hi,sub_div,div_self (by positivity : (N:ℝ) ≠ 0)]
  rw [eval_comp,eval_sub,eval_one,eval_X,he]
  have haz : P.eval (node N (N-j)) = g (node N (N-j)) := by
    simpa only [Nat.add_sub_cancel] using
      (interp_at (n := N+1) (j := N-j) (by omega) g (by omega))
  rw [haz]

/-- Absolute Lagrange coefficient after the numerator products have
been taken out. This is binom(N,i) times |g(i/N)|. -/
def nodalWeight (N : ℕ) (g : ℝ → ℝ) (i : ℕ) :=
  (N.factorial:ℝ) * (|g (node N i)| *
    ∏ j ∈ (Finset.range (N+1)).erase i, |((i:ℝ)-j)⁻¹|)

theorem interp_envelope (hN : 0 < N) {b : ℕ → ℝ}
    (hb : ∀ i ∈ Finset.range (N+1), nodalWeight N g i ≤ b i) (y : ℝ) :
    |(interp (N+1) g).eval (y/N)| ≤ envelope N b y := by
  simp only [interp,Nat.add_sub_cancel,Lagrange.interpolate_apply,eval_finsetSum,
    Lagrange.basis,eval_mul,eval_C,eval_prod]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold envelope
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have he (j : ℕ) : eval (y/N) (Lagrange.basisDivisor (node N i) (node N j)) =
      ((i:ℝ)-j)⁻¹ * (y-j) := by
    simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,node,← sub_div,inv_div]
    field_simp
  simp_rw [he,abs_mul,Finset.abs_prod,abs_mul,Finset.prod_mul_distrib]
  rw [le_div_iff₀ (by positivity)]
  have he' := mul_le_mul_of_nonneg_right (hb i hi)
    (Finset.prod_nonneg (s := (Finset.range (N+1)).erase i)
      (f := fun j : ℕ => |y-(j:ℝ)|) fun j _ => abs_nonneg _)
  unfold nodalWeight at he'
  convert he' using 1
  ring

theorem interp_first_abs (hN : 0 < N) (hy : y ∈ Icc (0:ℝ) 1) (h0 : |g 0| ≤ 1) :
    |(interp (N+1) g).eval (y/N)| ≤ majorant (positiveNodes N)
      reciprocal (fun i => |nodeTerm N g i|) y := by
  rw [expand_first hN]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (product_bounds reciprocal_mem hy).1]
    exact mul_le_of_le_one_right (product_bounds reciprocal_mem hy).1 h0
  · rw [abs_mul,abs_of_nonneg hy.1]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hy.1
    refine Finset.sum_le_sum fun i _ => ?_
    have hp := product_bounds (s := (positiveNodes N).erase i) (d := reciprocal)
      (fun j hj => reciprocal_mem j (Finset.mem_of_mem_erase hj)) hy
    rw [abs_mul,abs_of_nonneg hp.1]

def fourthWeight (i : ℕ) : ℝ := if i = 0 ∨ i = 3 then 1 else 5/6

/-- g is the normalized remainder pulled back to [0,1]. -/
structure Estimates (N : ℕ) (g : ℝ → ℝ) : Prop where
  endpoint : ∀ y ∈ Icc (0:ℝ) ((N:ℝ)/(N+1)), ∃ φ ≤ cardZero (positiveNodes N) reciprocal y,
    |g (y/N) - φ * g 0| ≤ φ + 2841/10000
  sum : ∑ i ∈ positiveNodes N, |nodeTerm N g i| ≤ ∑ i ∈ positiveNodes N, reciprocal i
  weights : ∀ i ∈ Finset.range (N+1), nodalWeight N g i ≤ (N:ℝ)/3
  fourth : N = 3 → ∀ i ∈ Finset.range 4, nodalWeight 3 g i ≤ fourthWeight i

theorem Estimates.left (E : Estimates N g) (hN : 3 ≤ N) (h0 : |g 0| ≤ 1)
    (hmid : ∀ y ∈ Icc ((N:ℝ)/(N+1)) (N/2),
      |g (y/N)| ≤ if N = 3 then (17:ℝ)/24 else 37/60)
    (hy : y ∈ Icc (0:ℝ) (N/2)) :
    |g (y/N) - (interp (N+1) g).eval (y/N)| ≤ 12841/10000 := by
  have hn : 0 < N := by omega
  have h3 : 3 ≤ (N:ℝ) := by exact_mod_cast hN
  by_cases h : y ≤ (N:ℝ)/(N+1)
  · obtain ⟨φ,hφ,hp⟩ := E.endpoint y ⟨hy.1,h⟩
    have hu : y ≤ 1 := h.trans ((div_le_one (by positivity)).mpr (by linarith))
    have hz := interpolation_first hn ⟨hy.1,hu⟩ h0 hφ hp E.sum
    linarith
  have hm := hmid y ⟨le_of_not_ge h,hy.2⟩
  refine (abs_sub _ _).trans ?_
  by_cases hc : 1 ≤ y
  · have hb := (interp_envelope hn E.weights y)
    have hβ := weighted_interior hN ⟨hc,by linarith [hy.2]⟩
      (b := fun _ => (N:ℝ)/3) (β := (N:ℝ)/3) (fun i hi => le_rfl) (by positivity)
    have hL : |(interp (N+1) g).eval (y/N)| ≤ 1/2 := by
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N)
      linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N),hβ]
    split at hm <;> linarith
  · by_cases hf : N = 3
    · subst N
      norm_num at h hm ⊢
      have hb := interp_envelope (by decide : 0 < 3) (E.fourth rfl) y
      have hr := hb.trans (strip_four ⟨by linarith,by linarith⟩)
      norm_num at hr
      linarith
    · simp only [hf, ↓reduceIte] at hm
      have hv : 4 ≤ (N:ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
      have hr := interp_first_abs hn ⟨hy.1,le_of_not_ge hc⟩ h0
      have hu : 4/5 ≤ y := (le_trans ((le_div_iff₀ (by positivity : 0 < (N:ℝ)+1)).mpr
        (by linarith)) (le_of_not_ge h))
      have he := hr.trans (strip_five (by omega) ⟨hu,le_of_not_ge hc⟩
        (fun i _ => abs_nonneg _) E.sum)
      linarith

/-- The outstanding analytic estimates in the normalized coordinates. -/
def Inputs (N : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, Normalized (N+1) g → Estimates N (fun t => g (((N:ℝ)+1)*t))

theorem Inputs.unit (hN : 3 ≤ N) (A : Inputs N) (H : Normalized (N+1) g)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |g (((N:ℝ)+1)*x) - (interp (N+1) (fun u => g (((N:ℝ)+1)*u))).eval x| ≤
      12841/10000 := by
  have hn : 0 < N := by omega
  have hl (f : ℝ → ℝ) (hf : Normalized (N+1) f)
      (u : ℝ) (hu : u ∈ Icc (0:ℝ) (1/2)) :
      |f (((N:ℝ)+1)*u) - (interp (N+1) (fun v => f (((N:ℝ)+1)*v))).eval u| ≤
        12841/10000 := by
    have h0 := (hf.node_bound (by omega) (Nat.zero_le _)).le
    have he := (A _ hf).left hN (by simpa using h0) (middle_scaled hN hf) (y := N*u)
      ⟨mul_nonneg (by positivity) hu.1,by nlinarith [hu.2,Nat.cast_nonneg (α := ℝ) N]⟩
    rwa [mul_div_cancel_left₀ _ (by positivity : (N:ℝ) ≠ 0)] at he
  by_cases h : x ≤ 1/2
  · exact hl g H x ⟨hx.1,h⟩
  have he := hl _ H.reflect (1-x) ⟨by linarith [hx.2],by linarith⟩
  rw [Nat.cast_succ, show (N:ℝ)+1-(N+1)*(1-x)=(N+1)*x by ring,
    show (fun v : ℝ => g ((N:ℝ)+1-(N+1)*v)) =
      (fun v => (fun t => g (((N:ℝ)+1)*t)) (1-v)) by funext v; congr 1;ring,
    reflected_interp hn (fun t => g (((N:ℝ)+1)*t)),eval_comp,eval_sub,eval_one,eval_X,sub_sub_cancel] at he
  exact he

theorem interp_scale (n : ℕ) (g : ℝ → ℝ) (c x : ℝ) :
    (interp n (fun t => c*g t)).eval x = c*(interp n g).eval x := by
  simp only [interp,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,Finset.mul_sum,
    mul_assoc]

theorem order_ge_four_of_inputs (hN : 3 ≤ N) (A : Inputs N) :
    IsInterpolationBound (N+1) (ENNReal.ofReal (12841/10000)) := by
  intro f hf
  let n := N+1
  have hn : 0 < n := by unfold n;omega
  have hn2 : 2 ≤ n := by unfold n;omega
  have hω : modulus n f (Icc 0 1) ≠ ⊤ := by
    obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf.abs
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (modulus_le_of_abs_le (M := |f a|) (fun _ hx => ha hx))
  let w := (modulus n f (Icc 0 1)).toReal
  have hw : 0 ≤ w := ENNReal.toReal_nonneg
  have hw' : ENNReal.ofReal w = modulus n f (Icc 0 1) := ENNReal.ofReal_toReal hω
  refine supDist_le_iff.mpr fun x hx => ?_
  rw [Real.eNorm_eq_ofReal_abs]
  suffices hh : |f x - (interp n f).eval x| ≤ 12841/10000*w by
    have hb := ENNReal.ofReal_le_ofReal hh
    rwa [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 12841/10000),hw'] at hb
  by_contra! h
  let v := (w + |f x - (interp n f).eval x|/(12841/10000))/2
  have hv : w < v := by unfold v; linarith
  have hv0 : 0 < v := hw.trans_lt hv
  have hc : Normalized n (fun t => v⁻¹ * residual n f (t/n)) := by
    refine ⟨dilate_residual hn hf _,?_⟩
    rw [dilate_modulus hn,← hw',← ENNReal.ofReal_mul (abs_nonneg _),abs_of_pos (by positivity)]
    exact (ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ hv0).mpr (by simpa using hv.le))).trans
      ENNReal.ofReal_one.le
  have hu := A.unit hN hc hx
  have het : (N:ℝ)+1 = n := by simp [n]
  simp only [het,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)] at hu
  rw [interp_scale,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < v⁻¹)] at hu
  have hu' := (inv_mul_le_iff₀ hv0).mp hu
  change |residual n f x - (interp n (residual n f)).eval x| ≤ _ at hu'
  rw [abs_sub_comm] at hu'
  unfold Kryakin.residual at hu'
  rw [interp_error_sub hn2 f (meanPoly_degree hn f),abs_sub_comm] at hu'
  unfold v at hu'
  linarith

end Whitney.Sendov
