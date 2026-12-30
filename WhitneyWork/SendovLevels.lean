import WhitneyLean
import WhitneyWork.SendovAsymptotic

/-! Consequences of the uniform pointwise estimate.
No assumption of attainment of the supremum is needed. -/
open scoped Topology
open Filter Set Whitney.Kryakin
noncomputable section
namespace Whitney.Sendov

def width (n : ℕ) := primeExcess n / scale n

theorem prime_pos (hp : ∀ᶠ n in atTop, 0 < starExcess n) :
    ∀ᶠ n in atTop, 0 < primeExcess n := by
  filter_upwards [hp,eventually_ge_atTop 2] with n hn h2
  exact hn.trans_le (star_le_prime h2)

theorem prime_zero (h : UpperEstimates)
    (hp : ∀ᶠ n in atTop, 0 < starExcess n) (ha : Tendsto starExcess atTop (𝓝 0)) :
    Tendsto primeExcess atTop (𝓝 0) := by
  have ht := ha.const_mul (1+1)
  rw [mul_zero] at ht
  exact tendsto_const_nhds.squeeze' ht (by
    filter_upwards [prime_pos hp] with n hn
    exact hn.le) (h.excess hp zero_lt_one)

theorem scale_left {n : ℕ} {t : ℝ} (ht : 0 < t) (hs : 2*t ≤ scale n) :
    t / scale n ∈ Ioo (0:ℝ) 1 ∧ location n (t/scale n) = t := by
  have hp : 0 < scale n := by linarith
  have hl : t/scale n ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨⟨by positivity,by linarith⟩,?_⟩
  rw [location,min_eq_left (by linarith : t/scale n ≤ 1-t/scale n),
    mul_div_cancel₀ _ hp.ne']

/-- The uniform statement, in particular allowing the multiplier to
approach zero with the order. The endpoint itself is excluded. -/
theorem near_limit (p : Profile primeExcess)
    (hp : ∀ᶠ n in atTop, 0 < primeExcess n) (ha : Tendsto primeExcess atTop (𝓝 0))
    {M : ℝ} (hM : 0 < M) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ∈ Ioc (0:ℝ) M,
      |(pointError n (r*width n)-1)/primeExcess n - (1-r)| ≤ ε := by
  let δ := ε/(2*(1+M))
  have hd : 0 < δ := by unfold δ; positivity
  have hsmall := ha.const_mul (M^2)
  rw [mul_zero] at hsmall
  filter_upwards [hp,p δ hd,ha.eventually (gt_mem_nhds zero_lt_one),
    scale_tendsto.eventually (eventually_ge_atTop (2*M)),
    hsmall.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))] with n hn h a1 s hq
  intro r hr
  let z := r*primeExcess n
  have hz : 0 < z := mul_pos hr.1 hn
  have hz' : z ≤ M * primeExcess n := mul_le_mul_of_nonneg_right hr.2 hn.le
  have hss : 2*z ≤ scale n := by nlinarith
  obtain ⟨hu,hl⟩ := scale_left hz hss
  have hh := h _ hu
  rw [hl] at hh
  have hq1 : z*z ≤ ε/2 * primeExcess n := by
    calc
      _ ≤ (M * primeExcess n)*(M * primeExcess n) := mul_self_le_mul_self hz.le hz'
      _ = M^2 * primeExcess n * primeExcess n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hq.le hn.le
  have ⟨_,hql,hzq,_⟩ := loss_bounds hz.le
  have hq2 : z - loss z ≤ ε/2 * primeExcess n := by nlinarith
  have hq3 : δ*(primeExcess n + loss z) ≤ ε/2 * primeExcess n := by
    calc
      _ ≤ δ*((1+M)*primeExcess n) := mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ = _ := by unfold δ; field_simp
  have hdv (x : ℝ) : x / primeExcess n - (1-r) =
      (x - (1-r)*primeExcess n) / primeExcess n := by field_simp
  rw [width,← mul_div_assoc,hdv,abs_div,abs_of_pos hn,
    div_le_iff₀ hn]
  change |(pointError n (z/scale n)-1) - (1-r)*primeExcess n| ≤ _
  obtain ⟨h1,h2⟩ := abs_le.mp hh
  unfold loss at hq2 hq3 hql h1 h2
  have hrz : r*primeExcess n = z := rfl
  apply abs_le.mpr
  constructor <;> linarith

theorem far_limit (p : Profile primeExcess)
    (hp : ∀ᶠ n in atTop, 0 < primeExcess n) (ha : Tendsto primeExcess atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => pointError n (t/scale n)) atTop (𝓝 (Real.exp (-t))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hp,p (ε/4) (by positivity),ha.eventually (gt_mem_nhds zero_lt_one),
    ha.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity)),
    scale_tendsto.eventually (eventually_ge_atTop (2*t))] with n hn h h1 h2 hs
  obtain ⟨hu,hz⟩ := scale_left ht hs
  have hh := h _ hu
  rw [hz] at hh
  have hq : loss t ≤ 1 := by unfold loss; linarith [Real.exp_pos (-t)]
  have he' : ε/4*(primeExcess n + loss t) ≤ ε/2 := by nlinarith
  rw [Real.dist_eq]
  have ⟨hl,hr⟩ := abs_le.mp hh
  apply abs_lt.mpr
  constructor <;> linarith

/-- The two inclusions for a moving level, in the variable q = 1-exp(-z).
It suffices that a_n ≤ K b_n. No monotonicity of the point error is used. -/
theorem moving_level (p : Profile primeExcess)
    (hp : ∀ᶠ n in atTop, 0 < primeExcess n) {b : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hb : ∀ᶠ n in atTop, primeExcess n ≤ K*b n) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n in atTop, ∀ u ∈ Ioo (0:ℝ) 1,
      (loss (location n u) ≤ (1-ε)*b n → interpolation n - b n < pointError n u) ∧
      ((1+ε)*b n ≤ loss (location n u) → pointError n u < interpolation n - b n) := by
  let δ := ε/(4*(K+1))
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_ge_atTop 4,hp,hb,p δ hd] with n hn ha hk hf
  intro u hu
  let q := loss (location n u)
  have hq : 0 ≤ q := (loss_bounds (location_nonneg hn hu)).1
  have hb' : 0 < b n := pos_of_mul_pos_right (ha.trans_le hk) hK.le
  have herr : δ*(primeExcess n+q) ≤ ε/4*(b n+q) := by
    calc
      _ ≤ δ*((K+1)*(b n+q)) := mul_le_mul_of_nonneg_left (by nlinarith) hd.le
      _ = _ := by unfold δ; field_simp
  have hdiv : ε/4*(b n+q) < ε/3*(b n+q) :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have h0 : |pointError n u - (interpolation n - q)| < ε/3*(b n+q) := by
    have hh := (hf u hu).trans_lt (herr.trans_lt hdiv)
    rwa [show Real.exp (-location n u) + primeExcess n = interpolation n - q by
      unfold q loss primeExcess; ring] at hh
  have ⟨hl,hr⟩ := abs_lt.mp h0
  change (q ≤ _ → _) ∧ (_ ≤ q → _)
  constructor
  · intro hm
    have : q ≤ b n := by nlinarith
    nlinarith
  · intro hm
    have : ε*(b n+q) ≤ 3*(q-b n) := by
      have hh := mul_le_mul_of_nonneg_left
        (show 0 ≤ q-(1+ε)*b n by linarith) (show 0 ≤ 3-ε by linarith)
      nlinarith [mul_nonneg (show 0 ≤ ε*(1-ε) by nlinarith) hb'.le]
    linarith

/-- Both sides of the transition at d_n. -/
theorem threshold (p : Profile primeExcess)
    (hp : ∀ᶠ n in atTop, 0 < primeExcess n) (ha : Tendsto primeExcess atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n in atTop, ∀ u ∈ Ioo (0:ℝ) 1,
      (min u (1-u) ≤ (1-ε)*width n → 1 < pointError n u) ∧
      ((1+ε)*width n ≤ min u (1-u) → pointError n u < 1) := by
  have hs := moving_level p hp (b := primeExcess) (K := 1) one_pos
    (by simp) (ε := ε/2) (by positivity) (by linarith)
  filter_upwards [eventually_ge_atTop 4,hp,hs,
    ha.eventually (gt_mem_nhds (show (0:ℝ) < ε/8 by positivity)),
    scale_tendsto.eventually (eventually_gt_atTop 0)] with n hn hpos hf hsmall hscale
  intro u hu
  have h := hf u hu
  rw [show interpolation n - primeExcess n = 1 by unfold primeExcess;ring] at h
  have ⟨_,hl,hz,_⟩ := loss_bounds (location_nonneg hn hu)
  constructor
  · intro hm
    rw [width,← mul_div_assoc,le_div_iff₀ hscale] at hm
    apply h.1
    apply hl.trans
    unfold location
    nlinarith
  · intro hm
    rw [width,← mul_div_assoc,div_le_iff₀ hscale] at hm
    have h0 : (1+ε)*primeExcess n ≤ location n u := by unfold location; linarith
    have h1 : (1+ε/2)*primeExcess n ≤ ε/4 := by nlinarith
    apply h.2
    by_contra! hq
    have hc : (1+ε)*primeExcess n*(1-loss (location n u)) ≤ loss (location n u) := by
      have hh := mul_le_mul_of_nonneg_right h0 (show 0 ≤ 1-loss (location n u) by linarith)
      linarith
    have hx : (1+ε)*(1-loss (location n u)) ≥ 1+ε/2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hx hpos.le]


def exceedance (n : ℕ) : Set ℝ :=
  {d | ∃ u ∈ Ioo (0:ℝ) 1, 1 < pointError n u ∧ d = min u (1-u)}

theorem critical_distance (p : Profile primeExcess)
    (hp : ∀ᶠ n in atTop, 0 < primeExcess n) (ha : Tendsto primeExcess atTop (𝓝 0)) :
    Tendsto (fun n => sSup (exceedance n)/width n) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hde : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  filter_upwards [hp,threshold p hp ha hd hd1,ha.eventually (gt_mem_nhds zero_lt_one),
    scale_tendsto.eventually (eventually_ge_atTop 2)] with n hn hf h1 hs
  have ht : 0 < scale n := by linarith
  have hw : 0 < width n := div_pos hn ht
  have hw' : width n ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith)
  let x := (1-δ)*width n
  have hx : 0 < x := mul_pos (by linarith) hw
  have hx' : x ≤ 1/2 := by unfold x; nlinarith
  have hm : min x (1-x) = x := min_eq_left (by linarith)
  have hmem : x ∈ exceedance n := ⟨x, ⟨hx,by linarith⟩,
    (hf x ⟨hx,by linarith⟩).1 hm.le, hm.symm⟩
  have hb : ∀ d ∈ exceedance n, d ≤ (1+δ)*width n := by
    rintro _ ⟨u,hu,hu',rfl⟩
    exact le_of_not_ge (fun h => (hf u hu).2 h |>.not_ge hu'.le)
  have hl := (le_div_iff₀ hw).mpr (show (1-δ) * width n ≤ sSup (exceedance n) from
    le_csSup ⟨_,hb⟩ hmem)
  have hu := (div_le_iff₀ hw).mpr (csSup_le ⟨_,hmem⟩ hb)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Whitney.Sendov
