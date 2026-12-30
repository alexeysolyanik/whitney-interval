import WhitneyLean
import WhitneyWork.SendovWeights
import WhitneyWork.SendovMoving
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Uniform decay between the two end cells. This part is independent
of both the sum of the nodal weights and the endpoint asymptotics. -/
open scoped Topology ENNReal
open Filter Set Polynomial Whitney.Kryakin
noncomputable section
namespace Whitney.Sendov

variable {N : ℕ} {f : ℝ → ℝ} {y : ℝ}

def shift (N : ℕ) := (harmonicSum N-1)/2
def decay (N : ℕ) := 20*(shift N ^ 2 * Real.exp (-shift N))

theorem harmonic_cast (N : ℕ) : (harmonic N : ℝ) = harmonicSum N := by
  simp [harmonic,harmonicSum,one_div]

theorem shift_tendsto : Tendsto shift atTop atTop := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop.2 ?_
  intro x
  filter_upwards [ht.eventually (eventually_ge_atTop (2*x+1)),eventually_ge_atTop 1] with N hn hn'
  change 2*x+1 ≤ Real.log N at hn
  have h := log_add_one_le_harmonic N
  rw [harmonic_cast] at h
  have hl := Real.log_le_log (by positivity : 0 < (N:ℝ))
    (show (N:ℝ) ≤ ↑(N+1:ℕ) by simp)
  unfold shift
  linarith

theorem decay_tendsto : Tendsto decay atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp shift_tendsto).const_mul 20
  rwa [mul_zero] at h

theorem inv_shift (hN : 3 ≤ N) : 1/(N:ℝ) ≤ Real.exp (-shift N) := by
  have hn : 0 < (N:ℝ) := by positivity
  have he := harmonic_le_one_add_log N
  rw [harmonic_cast] at he
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hx : 1/(N:ℝ) = Real.exp (-(Real.log N)) := by
    rw [Real.exp_neg,Real.exp_log hn,one_div]
  rw [hx,Real.exp_le_exp]
  unfold shift
  linarith

theorem card_exp (hy : y ∈ Icc (0:ℝ) 1) (s : Finset ℕ)
    (hd : ∀ i ∈ s, reciprocal i ∈ Icc (0:ℝ) 1) :
    cardZero s reciprocal y ≤ Real.exp (-y * ∑ i ∈ s, reciprocal i) := by
  induction s using Finset.induction_on with
  | empty => simp [cardZero]
  | @insert i s hi ih =>
    have h := hd i (Finset.mem_insert_self _ _)
    have h' := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hx : 0 ≤ 1 - y * reciprocal i :=
      sub_nonneg.mpr ((mul_le_of_le_one_left h.1 hy.2).trans h.2)
    rw [cardZero,Finset.prod_insert hi,Finset.sum_insert hi,mul_add,Real.exp_add]
    refine (mul_le_mul_of_nonneg_left h' hx).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    linarith [Real.add_one_le_exp (-y*reciprocal i)]

theorem sum_reciprocal (N : ℕ) :
    ∑ i ∈ positiveNodes N, reciprocal i = harmonicSum N := by
  have hz : 0 ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
  rw [positiveNodes,Finset.sum_erase_eq_sub hz,Finset.sum_range_succ']
  simp [reciprocal,harmonicSum]

theorem weight_H (hN : 3 ≤ N) (H : Normalized (N+1) f) (i : ℕ) (hi : i ≤ N) :
    nodalWeight N (pull N f) i ≤ 1 + harmonicSum N := by
  have hh : 0 ≤ harmonicSum N := by unfold harmonicSum; positivity
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (N:ℝ)+1)
  linarith [weight_cap hN H hi]

theorem coarse_terms (hN : 3 ≤ N) (H : Normalized (N+1) f) :
    ∑ i ∈ positiveNodes N, |nodeTerm N (pull N f) i| ≤
      (1+harmonicSum N)*harmonicSum N := by
  conv_rhs => rhs; rw [← sum_reciprocal N]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))
  rw [term_eq_weight hi,reciprocal,mul_one_div]
  exact div_le_div_of_nonneg_right (weight_H hN H i hi') (by positivity)

theorem strip_decay (hN : 3 ≤ N) (H : Normalized (N+1) f)
    (hy : y ∈ Icc (1/2:ℝ) 1) :
    |(interp (N+1) (pull N f)).eval (y/N)| ≤
      (1+harmonicSum N)^2 * Real.exp (-shift N) := by
  have hh : 1 ≤ harmonicSum N := by
    have hc := harmonic_mono (show 1 ≤ N by omega)
    simpa [harmonicSum] using hc
  have h1 : 1 ∈ positiveNodes N := Finset.mem_erase.mpr
    ⟨by decide, Finset.mem_range.mpr (by omega)⟩
  have h0 := (H.node_bound (by omega) (Nat.zero_le _)).le
  have h0' : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1],hy.2⟩
  have hp := card_exp h0' ((positiveNodes N).erase 1)
    (fun i hi => reciprocal_mem i (Finset.mem_of_mem_erase hi))
  rw [Finset.sum_erase_eq_sub h1,sum_reciprocal,show reciprocal 1 = 1 by norm_num [reciprocal]] at hp
  have hp' := hp.trans (Real.exp_le_exp.mpr (show -y*(harmonicSum N-1) ≤ -shift N by
    unfold shift
    nlinarith [hy.1]))
  refine (interp_first_abs (by omega) h0' (g := pull N f) (by simpa [pull] using h0)).trans ?_
  have hh' := first_estimate h1 (by norm_num [reciprocal]) reciprocal_mem
    (b := fun i => |nodeTerm N (pull N f) i|) (fun i _ => abs_nonneg _) h0'
  refine hh'.trans ?_
  rw [mul_comm ((1+harmonicSum N)^2)]
  have hs : 0 ≤ ∑ i ∈ positiveNodes N, |nodeTerm N (pull N f) i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hx := mul_le_of_le_one_left hs hy.2
  exact mul_le_mul hp' (by nlinarith [coarse_terms hN H,h0'.1])
    (add_nonneg (sub_nonneg.mpr hy.2) (mul_nonneg h0'.1 hs)) (Real.exp_pos _).le

theorem interior_decay (hN : 3 ≤ N) (H : Normalized (N+1) f)
    (hy : y ∈ Icc (1:ℝ) (N-1)) :
    |(interp (N+1) (pull N f)).eval (y/N)| ≤
      (1+harmonicSum N)^2 * Real.exp (-shift N) := by
  have hh : 1 ≤ harmonicSum N := by
    have hc := harmonic_mono (show 1 ≤ N by omega)
    simpa [harmonicSum] using hc
  have hw := weighted_interior hN hy (b := nodalWeight N (pull N f)) (β := 1+harmonicSum N)
    (fun i hi => weight_H hN H i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (by linarith)
  refine (interp_envelope (by omega) (g := pull N f) (b := nodalWeight N (pull N f))
    (fun _ _ => le_rfl) y).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_shift hN) (sq_nonneg _))
  rw [mul_one_div,le_div_iff₀ (by positivity : 0 < (N:ℝ)),mul_comm]
  nlinarith

theorem left_decay (hN : 3 ≤ N) (hs : 1 ≤ shift N) (H : Normalized (N+1) f)
    {u : ℝ} (hu : 1 ≤ ((N:ℝ)+1)*u) (hu' : u ≤ 1/2) :
    |(interp (N+1) (pull N f)).eval u - pull N f u| ≤ decay N := by
  let y := (N:ℝ)*u
  have hn : 3 ≤ (N:ℝ) := by exact_mod_cast hN
  have hhi : 1 ≤ harmonicSum N := by unfold shift at hs; linarith
  have h1 : 0 < 1+harmonicSum N := by linarith
  have hy : 1/2 ≤ y := by unfold y; nlinarith
  have hy' : y ≤ (N:ℝ)-1 := by unfold y; nlinarith
  have hi : |(interp (N+1) (pull N f)).eval u| ≤
      (1+harmonicSum N)^2 * Real.exp (-shift N) := by
    conv_lhs => rw [show u = y/N from (mul_div_cancel_left₀ _ (by positivity)).symm]
    rcases le_total y 1 with h|h
    · exact strip_decay hN H ⟨hy,h⟩
    exact interior_decay hN H ⟨h,hy'⟩
  have hg : |pull N f u| ≤ (1+harmonicSum N) * Real.exp (-shift N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_shift hN) h1.le)
    rw [mul_one_div,le_div_iff₀ (by positivity : 0 < (N:ℝ)),mul_comm,pull]
    have hh := middle_price (by omega) H (x:=((N:ℝ)+1)*u) hu
      (by rw [Nat.cast_succ]; nlinarith)
    rw [Nat.cast_succ,Nat.add_sub_cancel] at hh
    linarith [abs_nonneg (f (((N:ℝ)+1)*u))]
  refine (abs_sub _ _).trans ((add_le_add hi hg).trans ?_)
  rw [← add_mul,decay,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have he : 1+harmonicSum N = 2+2*shift N := by unfold shift; ring
  rw [he]
  nlinarith

theorem point_left_decay (hN : 3 ≤ N) (hs : 1 ≤ shift N)
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hl : 1 ≤ ((N:ℝ)+1)*u) (hu' : u ≤ 1/2) :
    pointError (N+1) u ≤ decay N := by
  refine (pointError_lub (by omega) (Ioo_subset_Icc_self hu)).2 ?_
  rintro _ ⟨g,hg,hω,rfl⟩
  let n := N+1
  have hn : 0 < n := by unfold n; omega
  let f := fun t => 1 * residual n g (t/n)
  have hc : Normalized n f := by
    refine ⟨dilate_residual hn hg _,?_⟩
    unfold f
    rw [dilate_modulus hn,abs_one,ENNReal.ofReal_one,one_mul]
    exact hω
  have he : pull N f = residual (N+1) g := by
    funext t
    have hh : (N:ℝ)+1 = n := by simp [n]
    simp only [pull,f,hh,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0),one_mul]
    rfl
  have hb := left_decay hN hs hc hl hu'
  rw [he] at hb
  unfold Kryakin.residual at hb
  rw [interp_sub (by omega) g (meanPoly_degree (by omega) g),eval_sub,sub_sub_sub_cancel_right] at hb
  exact hb

theorem middle_decay (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ Ioo (0:ℝ) 1, harmonicSum n ≤ location n u → pointError n u ≤ ε := by
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((shift_tendsto.eventually (eventually_ge_atTop 1)).and
      (decay_tendsto.eventually (gt_mem_nhds he)))
  filter_upwards [eventually_ge_atTop (K+4)] with n hn
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨hs,hdec⟩ := hK N (by omega)
  intro u hu hl
  have hh : 0 < harmonicSum (N+1) := by linarith [harmonic_two (show 4 ≤ N+1 by omega)]
  have he' : 1 ≤ ((N:ℝ)+1) * min u (1-u) := by
    apply le_of_mul_le_mul_left _ hh
    unfold location scale at hl
    rw [Nat.cast_succ] at hl
    linarith
  refine le_trans ?_ hdec.le
  rcases le_total u (1-u) with h|h
  · rw [min_eq_left h] at he'
    exact point_left_decay (by omega) hs hu he' (by linarith)
  rw [min_eq_right h] at he'
  rw [← pointError_reflect (by omega) (Ioo_subset_Icc_self hu)]
  exact point_left_decay (by omega) hs ⟨by linarith [hu.2],by linarith [hu.1]⟩ he' (by linarith)

def EndUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ Ioo (0:ℝ) 1,
    location n u ≤ harmonicSum n →
    pointError n u ≤ Real.exp (-(location n u)) + starExcess n +
      ε*(starExcess n + min (location n u) 1)

theorem EndUpper.estimates (h : EndUpper) : UpperEstimates := ⟨h, middle_decay⟩

theorem equivalent_of_endpoint (h : EndUpper) {C θ : ℝ} (hC : 0 < C)
    (hh : Tendsto (fun n => starExcess n / asymptoticTerm C θ n) atTop (𝓝 1)) :
    Tendsto (fun n => primeExcess n / asymptoticTerm C θ n) atTop (𝓝 1) :=
  tsvetkov_equivalent h.estimates hC hh

end Whitney.Sendov
