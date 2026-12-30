import WhitneyLean
import WhitneyWork.SendovPointwise

/-! Asymptotics in Section 11. The analytic estimates used in this file
are explicit hypotheses. The unit ball, its supremum and both Whitney
constants are the ones in the interpolation and half-line proofs. -/

open scoped ENNReal Topology
open Filter Set Whitney.Kryakin
noncomputable section
namespace Whitney.Sendov

def starExcess (n : ℕ) := 2*(WStar n).toReal - 1
def primeExcess (n : ℕ) := interpolation n - 1
def scale (n : ℕ) := (n:ℝ) * harmonicSum n
def location (n : ℕ) (u : ℝ) := scale n * min u (1-u)
def loss (z : ℝ) := 1 - Real.exp (-z)

theorem loss_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ loss z ∧ loss z ≤ z ∧ z ≤ (1+z)*loss z ∧ min z 1 ≤ 2*loss z := by
  have h : (1+z)*Real.exp (-z) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _),add_comm]
    exact Real.add_one_le_exp z
  have hl : 0 ≤ loss z := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hu : z ≤ (1+z)*loss z := by unfold loss; linarith
  refine ⟨hl,by unfold loss; linarith [Real.add_one_le_exp (-z)],hu,?_⟩
  rcases le_total z 1 with h'|h'
  · rw [min_eq_left h']
    nlinarith
  · rw [min_eq_right h']
    by_contra! h''
    nlinarith

theorem scale_tendsto : Tendsto scale atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact le_mul_of_one_le_right (by positivity) (by linarith [harmonic_two hn] :
    1 ≤ harmonicSum n)

theorem location_nonneg {n : ℕ} (hn : 4 ≤ n) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    0 ≤ location n u := by
  have hh : 0 < harmonicSum n := by linarith [harmonic_two hn]
  exact mul_nonneg (by unfold scale; positivity) (le_min hu.1.le (sub_nonneg.mpr hu.2.le))

/-- The upper estimate at either end and the small middle-interval
bound. The latter is weaker than O(1/n) and suffices here. -/
structure UpperEstimates : Prop where
  endpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ Ioo (0:ℝ) 1,
    location n u ≤ harmonicSum n →
    pointError n u ≤ Real.exp (-(location n u)) + starExcess n +
      ε*(starExcess n + min (location n u) 1)
  middle : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ Ioo (0:ℝ) 1,
    harmonicSum n ≤ location n u → pointError n u ≤ ε

/-- Required only for the pointwise lower estimate. This is the conclusion
of the half-line construction for bounded z, before taking the uniform limit. -/
def LocalLower : Prop :=
  ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ Ioo (0:ℝ) 1,
    location n u ≤ M → Real.exp (-(location n u)) + starExcess n -
      ε*(starExcess n + location n u) ≤ pointError n u

/-- Uniform little-o statement with an arbitrary reference excess. -/
def Profile (A : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ Ioo (0:ℝ) 1,
    |pointError n u - (Real.exp (-(location n u)) + A n)| ≤
        ε*(A n + loss (location n u))

theorem UpperEstimates.uniform (h : UpperEstimates)
    (hp : ∀ᶠ n in atTop, 0 < starExcess n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ Ioo (0:ℝ) 1,
    pointError n u ≤ Real.exp (-(location n u)) + starExcess n +
      ε*(starExcess n + loss (location n u)) := by
  filter_upwards [eventually_ge_atTop 4,hp,h.endpoint (ε/2) (by positivity),
    h.middle (ε/2) (by positivity)] with n hn ha h1 h2
  intro u hu
  have ⟨_,_,_,hl⟩ := loss_bounds (location_nonneg hn hu)
  rcases le_total (location n u) (harmonicSum n) with hc|hc
  · exact (h1 u hu hc).trans (by nlinarith)
  · have hm : 1 ≤ location n u := by linarith [harmonic_two hn]
    rw [min_eq_right hm] at hl
    exact (h2 u hu hc).trans (by nlinarith [Real.exp_pos (-(location n u))])

/-- Uniform pointwise asymptotics on the open interval. -/
theorem pointwise_of_local (h : UpperEstimates) (l : LocalLower)
    (hp : ∀ᶠ n in atTop, 0 < starExcess n)
    (ha : Tendsto starExcess atTop (𝓝 0)) : Profile starExcess := by
  intro ε he
  obtain ⟨M,hm,hM⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
      (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity)))).exists
  have hm' : 0 < M := by linarith
  have ht := ha.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))
  filter_upwards [eventually_ge_atTop 4,hp,ht,h.uniform hp he,
    l M hm' (ε/(1+M)) (by positivity)] with n hn hA ha' hupp hlo
  intro u hu
  have hz := location_nonneg hn hu
  obtain ⟨hl,_,hzz,hmin⟩ := loss_bounds hz
  apply abs_le.mpr
  refine ⟨?_,by linarith [hupp u hu]⟩
  rcases le_total (location n u) M with h0|h0
  · have hsmall : ε/(1+M)*(starExcess n + location n u) ≤
        ε*(starExcess n + loss (location n u)) := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ he.le
      nlinarith
    linarith [hlo u hu h0]
  · have h1 := (Real.exp_le_exp.mpr (neg_le_neg h0)).trans hM.le
    rw [min_eq_right (hm.trans h0)] at hmin
    have hh := pointError_nonneg (show 2 ≤ n by omega) (Ioo_subset_Icc_self hu)
    nlinarith

theorem star_le_prime {n : ℕ} (hn : 2 ≤ n) : starExcess n ≤ primeExcess n :=
  sub_le_sub_right (half_le_interpolation hn) _

/-- Only the upper estimates and Whitney's unconditional comparison are
needed to obtain the equivalent of the scalar interpolation excess. -/
theorem UpperEstimates.excess (h : UpperEstimates)
    (hp : ∀ᶠ n in atTop, 0 < starExcess n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, primeExcess n ≤ (1+ε)*starExcess n := by
  let δ := min ε 1
  have hd : 0 < δ := lt_min he zero_lt_one
  filter_upwards [eventually_ge_atTop 4,hp,h.uniform hp hd] with n hn ha hu
  have hi : interpolation n ≤ 1 + (1+ε)*starExcess n := by
    apply interpolation_le (by omega) (by positivity)
    intro u hv
    have hl := (loss_bounds (location_nonneg hn hv)).1
    have hz := mul_le_mul_of_nonneg_right (show δ ≤ ε from min_le_left _ _) ha.le
    have hx := mul_le_mul_of_nonneg_right (show δ ≤ 1 from min_le_right _ _) hl
    have h1 := hu u hv
    unfold loss at h1 hx
    linarith
  unfold primeExcess
  linarith

theorem scalar_ratio (h : UpperEstimates) (hp : ∀ᶠ n in atTop, 0 < starExcess n) :
    Tendsto (fun n => primeExcess n / starExcess n) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [eventually_ge_atTop 2,hp] with n hn ha
    exact hr.trans_le ((le_div_iff₀ ha).mpr (by simpa using star_le_prime hn))
  · intro r hr
    filter_upwards [hp,h.excess hp (show 0 < (r-1)/2 by linarith)] with n ha ht
    apply (div_lt_iff₀ ha).mpr
    exact ht.trans_lt (mul_lt_mul_of_pos_right (by linarith) ha)

def asymptoticTerm (C θ : ℝ) (n : ℕ) :=
  2*C * Real.exp (-θ * Real.sqrt (Real.log n)) / ((n:ℝ) * Real.log n)

/-- Tsvetkov's scalar equivalent conditional on the analytic upper
estimates and the half-line equivalent with the stated constants. -/
theorem tsvetkov_equivalent (h : UpperEstimates) {C θ : ℝ} (hC : 0 < C)
    (hh : Tendsto (fun n => starExcess n / asymptoticTerm C θ n) atTop (𝓝 1)) :
    Tendsto (fun n => primeExcess n / asymptoticTerm C θ n) atTop (𝓝 1) := by
  have hp : ∀ᶠ n in atTop, 0 < starExcess n := by
    filter_upwards [eventually_ge_atTop 2,hh.eventually (lt_mem_nhds zero_lt_one)] with n hn ha
    have hx : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    have ht : 0 < asymptoticTerm C θ n := by
      have := Real.log_pos hx
      unfold asymptoticTerm
      positivity
    simpa using (lt_div_iff₀ ht).mp ha
  have hlim := (scalar_ratio h hp).mul hh
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hp] with n hn
  exact div_mul_div_cancel₀ hn.ne'

theorem prime_profile (h : UpperEstimates) (l : LocalLower)
    (hp : ∀ᶠ n in atTop, 0 < starExcess n)
    (ha : Tendsto starExcess atTop (𝓝 0)) : Profile primeExcess := by
  intro ε he
  have h2 : 0 < ε/2 := by positivity
  filter_upwards [eventually_ge_atTop 4,hp,h.excess hp h2,
    pointwise_of_local h l hp ha (ε/2) h2] with n hn hap hb hf
  intro u hu
  have hle := star_le_prime (show 2 ≤ n by omega)
  have hz := (loss_bounds (location_nonneg hn hu)).1
  have ⟨hl,hr⟩ := abs_le.mp (hf u hu)
  apply abs_le.mpr
  constructor <;> nlinarith

end Whitney.Sendov
