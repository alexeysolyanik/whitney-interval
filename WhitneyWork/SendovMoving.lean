import WhitneyLean
import WhitneyWork.SendovLevels

/-! Locating levels which may vary with the order. The analytic input
is the uniform profile. We use no continuity of the pointwise supremum. -/
open scoped Topology
open Filter Set Whitney.Kryakin
noncomputable section
namespace Whitney.Sendov

theorem loss_mono : Monotone loss := by
  intro x y h
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) _

theorem log_location {b κ δ : ℝ} (hb : 0 < b) (hk : 0 < κ) (hu : b ≤ 1-κ)
    (hd : 0 < δ) (hd1 : δ < 1) :
    let s := -Real.log (1-b)
    b ≤ s ∧ s ≤ -Real.log κ ∧
    loss ((1-δ)*s) ≤ (1-κ*δ/2)*b ∧
    (1+κ*δ/2)*b ≤ loss ((1+δ)*s) := by
  let s := -Real.log (1-b)
  have he : Real.exp (-s) = 1-b := by
    unfold s
    rw [neg_neg,Real.exp_log (by linarith)]
  have hs : b ≤ s := by linarith [Real.add_one_le_exp (-s)]
  refine ⟨hs,neg_le_neg (Real.log_le_log hk (by linarith)), ?_, ?_⟩
  · have hl := Real.add_one_le_exp (δ*s)
    have hx : Real.exp (δ*s) ≥ δ*b+1 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1-b)
    have hy : κ*(δ*b) ≤ (1-b)*(δ*b) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    change loss ((1-δ)*s) ≤ _
    rw [loss,show -((1-δ)*s) = -s + δ*s by ring,Real.exp_add,he]
    linarith [show 0 ≤ κ*δ*b by positivity]
  · have hz : δ*b ≤ 1 := by nlinarith
    have hl := (loss_bounds (show 0 ≤ δ*b by positivity)).2.2.2
    rw [min_eq_left hz] at hl
    have hx : δ*b ≤ 2*loss (δ*s) := hl.trans (by
      have hh := loss_mono (mul_le_mul_of_nonneg_left hs hd.le)
      linarith)
    have hm := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1-b)
    have hy : κ*(δ*b) ≤ (1-b)*(δ*b) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    unfold loss at hm
    change _ ≤ loss ((1+δ)*s)
    rw [loss,show -((1+δ)*s) = -s + -(δ*s) by ring,Real.exp_add,he]
    linarith

def levelDistances (n : ℕ) (c : ℝ) : Set ℝ :=
  {d | ∃ u ∈ Ioo (0:ℝ) 1, c < pointError n u ∧ d = min u (1-u)}

set_option maxHeartbeats 850000 in
theorem moving_distance (p : Profile primeExcess)
    (hp : ∀ᶠ n in atTop, 0 < primeExcess n) (ha : Tendsto primeExcess atTop (𝓝 0))
    {c : ℕ → ℝ} {κ η : ℝ} (hk : 0 < κ) (he : 0 < η)
    (hc : ∀ᶠ n in atTop, κ ≤ c n)
    (hb : ∀ᶠ n in atTop, η * primeExcess n ≤ interpolation n - c n) :
    Tendsto (fun n => sSup (levelDistances n (c n)) /
      (-Real.log (1-(interpolation n - c n)) / scale n)) atTop (𝓝 1) := by
  let b := fun n => interpolation n - c n
  let k := min (κ/2) (1/2)
  have hk0 : 0 < k := lt_min (by positivity) (by norm_num)
  have hk1 : k ≤ 1/2 := min_le_right _ _
  have hb' : ∀ᶠ n in atTop, primeExcess n ≤ η⁻¹*b n := by
    filter_upwards [hb] with n hn
    rw [le_inv_mul_iff₀ he]
    exact hn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hde : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have h1 : k*δ/2 < 1 := by nlinarith
  have hf := moving_level p hp (inv_pos.mpr he) hb' (by positivity) h1
  filter_upwards [hp,ha.eventually (gt_mem_nhds hk0),hc,hb,hf,
    scale_tendsto.eventually (eventually_ge_atTop (2*(-Real.log k)))] with n hn hnk hcn hbn hf' hs
  have hb0 : 0 < b n := (mul_pos he hn).trans_le hbn
  have hb1 : b n ≤ 1-k := by
    have h2 : k ≤ κ/2 := min_le_left _ _
    unfold primeExcess at hnk
    unfold b
    linarith
  let s := -Real.log (1-b n)
  obtain ⟨hl,hu,hlow,hhigh⟩ := log_location hb0 hk0 hb1 hd hd1
  have hs0 : 0 < s := hb0.trans_le hl
  have h2 : 2*s ≤ scale n := (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans hs
  have ht : 0 < scale n := by linarith
  let w := s / scale n
  have hw : 0 < w := div_pos hs0 ht
  have hw' : w ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith)
  let x := (1-δ)*w
  have hx : 0 < x := mul_pos (by linarith) hw
  have hx' : x ≤ 1/2 := by unfold x; nlinarith
  have hm : min x (1-x) = x := min_eq_left (by linarith)
  have hr : location n x = (1-δ)*s := by
    rw [location,hm]
    unfold x w
    field_simp
  have hi : interpolation n - b n = c n := by unfold b; ring
  have hmem : x ∈ levelDistances n (c n) := by
    refine ⟨x, ⟨hx,by linarith⟩, ?_,hm.symm⟩
    rw [← hi]
    apply (hf' x ⟨hx,by linarith⟩).1
    rwa [hr]
  have htop : ∀ d ∈ levelDistances n (c n), d ≤ (1+δ)*w := by
    rintro _ ⟨u,hu',hv,rfl⟩
    by_contra! h
    have hnext : (1+δ)*s ≤ location n u := by
      unfold location
      unfold w at h
      rw [← mul_div_assoc,div_lt_iff₀ ht] at h
      linarith
    have hh := (hf' u hu').2 (hhigh.trans (loss_mono hnext))
    rw [hi] at hh
    exact hh.not_ge hv.le
  have hlo := (le_div_iff₀ hw).mpr (show (1-δ)*w ≤ sSup (levelDistances n (c n)) from
    le_csSup ⟨_,htop⟩ hmem)
  have hhi := (div_le_iff₀ hw).mpr (csSup_le ⟨_,hmem⟩ htop)
  rw [Real.dist_eq]
  change |sSup (levelDistances n (c n))/w-1| < ε
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Whitney.Sendov
