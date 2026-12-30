import WhitneyLean
import WhitneyWork.Kryakin

/-!
Point interpolation at all n equally spaced nodes including 0 and 1.
We use the existing grid of Kryakin, with n−1 subintervals. The infimum of
the admissible factors in IsInterpolationBound is the paper's W′ₙ.
-/

open scoped ENNReal
open Polynomial Set
noncomputable section
namespace Whitney.Sendov

variable {n : ℕ} {f : ℝ → ℝ} {K : ℝ≥0∞}

/-- The polynomial denoted by L_{n-1}f. -/
def interp (n : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate (Finset.range n) (Kryakin.node (n-1))
    (fun j => f (Kryakin.node (n-1) j))

def IsInterpolationBound (n : ℕ) (K : ℝ≥0∞) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    supDist f (fun x => (interp n f).eval x) (Icc 0 1) ≤ K * modulus n f (Icc 0 1)

theorem interp_degree (hn : 2 ≤ n) (f : ℝ → ℝ) : (interp n f).degree < n := by
  simpa only [interp,Finset.card_range,Nat.cast_withBot] using
    Lagrange.degree_interpolate_lt (s := Finset.range n)
      (fun j => f (Kryakin.node (n-1) j)) (Kryakin.node_injective (n := n-1) (by omega)).injOn

theorem interp_at (hn : 2 ≤ n) (f : ℝ → ℝ) {j : ℕ} (hj : j < n) :
    (interp n f).eval (Kryakin.node (n-1) j) = f (Kryakin.node (n-1) j) :=
  Lagrange.eval_interpolate_at_node _
    (Kryakin.node_injective (n := n-1) (by omega)).injOn (Finset.mem_range.mpr hj)

theorem interp_sub (hn : 2 ≤ n) (f : ℝ → ℝ) {P : ℝ[X]} (hp : P.degree < n) :
    interp n (fun x => f x - P.eval x) = interp n f - P := by
  have he := Lagrange.eq_interpolate (s := Finset.range n)
    (Kryakin.node_injective (n := n-1) (by omega)).injOn
    (f := P) (by simpa only [Finset.card_range] using hp)
  exact (map_sub (Lagrange.interpolate (Finset.range n) (Kryakin.node (n-1)))
    (fun j => f (Kryakin.node (n-1) j)) (fun j => P.eval (Kryakin.node (n-1) j))).trans
    (congrArg (interp n f - ·) he.symm)

theorem interp_error_sub (hn : 2 ≤ n) (f : ℝ → ℝ) {P : ℝ[X]} (hp : P.degree < n) (x : ℝ) :
    (interp n (fun t => f t - P.eval t)).eval x - (f x - P.eval x) =
    (interp n f).eval x - f x := by rw [interp_sub hn f hp,eval_sub]; ring

theorem W_le_of_interpolation (hn : 2 ≤ n) (hK : IsInterpolationBound n K) :
    W n ≤ K := by
  apply whitneyConst_le
  intro f hf _
  exact (bestApprox_le (interp_degree hn f)).trans (hK f hf)

theorem interp_two (f : ℝ → ℝ) (x : ℝ) :
    (interp 2 f).eval x = (1-x)*f 0 + x*f 1 := by
  norm_num [interp, Lagrange.interpolate_apply, Lagrange.basis, Finset.erase_insert_of_ne,
    show Finset.range 2 = {0,1} by decide, Lagrange.basisDivisor,Kryakin.node]
  ring

theorem interp_three (f : ℝ → ℝ) (x : ℝ) :
    (interp 3 f).eval x =
      (1-x)*(1-2*x)*f 0 + 4*x*(1-x)*f (1/2) - x*(1-2*x)*f 1 := by
  norm_num [interp, Lagrange.interpolate_apply, Lagrange.basis, Finset.erase_insert_of_ne,
    show Finset.range 3 = {0,1,2} by decide, Lagrange.basisDivisor,Kryakin.node]
  ring

/-- Order two in the proof of Theorem 2. Choose the endpoint towards which
the doubled step stays in the interval. -/
theorem order_two : IsInterpolationBound 2 1 := by
  intro f hf
  let u := fun t => f t - (interp 2 f).eval t
  have hu : ContinuousOn u (Icc 0 1) := hf.sub (interp 2 f).continuous.continuousOn
  have hu0 : u 0 = 0 := by simp [u,interp_two]
  have hu1 : u 1 = 0 := by simp [u,interp_two]
  have hm : modulus 2 u (Icc 0 1) = modulus 2 f (Icc 0 1) :=
    modulus_sub_polynomial (interp_degree (by decide) f)
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hu.abs
  obtain ⟨a,ha,ha0,hy⟩ : ∃ a : ℝ, a ∈ Icc (0:ℝ) 1 ∧ u a = 0 ∧ 2*x-a ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hx0,hx1⟩ := hx
    by_cases h : x ≤ 1/2
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,hu0,⟨by linarith, by linarith⟩⟩
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,hu1,⟨by linarith, by linarith⟩⟩
  have hD : ‖diff 2 (x-a) u a‖ₑ ≤ modulus 2 u (Icc 0 1) := by
    refine le_modulus (fun j hj => ?_)
    interval_cases j
    · simpa using ha
    · simpa using hx
    · push_cast
      rwa [show a+2*(x-a) = 2*x-a by ring]
  have e : diff 2 (x-a) u a = u (2*x-a)-2*u x := by
    norm_num [diff, Finset.sum_range_succ,Nat.choose,ha0,show a+2*(x-a)=2*x-a by ring]
    ring
  have hb : |u x| ≤ |u (2*x-a)-2*u x| := by
    have H := hmax hy
    change |u (2*x-a)| ≤ |u x| at H
    have T := abs_sub_le (2*u x) (u (2*x-a)) 0
    rw [sub_zero, sub_zero, abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at T
    linarith
  rw [one_mul,← hm]
  rw [e,Real.eNorm_eq_ofReal_abs] at hD
  refine supDist_le_iff.mpr fun t ht => ?_
  rw [Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_le_ofReal (le_trans (hmax ht) hb)).trans hD

end Whitney.Sendov
