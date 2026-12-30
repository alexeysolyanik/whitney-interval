import WhitneyLean
import WhitneyWork.MaximumShort

open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

variable {n : ℕ} {f : ℝ → ℝ} {a b c d x y t : ℝ}

theorem variation_cost (H : Normalized n f) (hh : 9 ≤ harmonicSum n)
    (hu : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c) (hg : Short n t c) :
    let P := interpolant n (shiftedMass n f x (1-x/n))
    |(derivative P).eval t - phi n t * (derivative P).eval 0| ≤ 10/9*c*(harmonicSum n*x) := by
  let p := shiftedMass n f x (1-x/n)
  have hn := order_of_nine hh
  have hn' : 250 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : |p 0| ≤ x := by
    simpa [p,shiftedMass,coeff] using primitive_small H hu
      (x := x) ⟨hx.1,by linarith [hx.2]⟩
  have hs : ∑ i ∈ indices n, edge n f x i ≤ x*(harmonicSum n-1) := by
    rw [sum_indices];exact H.saving (by omega) hx.1 hx.2
  have hr : |∑ i ∈ indices n, p i / (i:ℝ) * drift n i t| ≤ x*(harmonicSum n-1)*(10/9*c) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 10/9*c)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [abs_mul, ← shifted_edge]
    exact mul_le_mul_of_nonneg_left (derivDrift hh hc hg hi) (abs_nonneg _)
  dsimp only
  rw [derivative_gap]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have ha := mul_le_mul (originDrift hh hc hg) hp (abs_nonneg _) (by positivity)
  change |deriv (fullProduct n) t + harmonicSum n * phi n t| * |p 0| +
    |∑ i ∈ indices n, p i / (i:ℝ) * drift n i t| ≤ _
  linarith only [ha,hr]

def nearCost (a b d : ℝ) := allowance b + (1122/1000)*a*envelope b d

theorem near_bound (H : Normalized n f) (hh : 9 ≤ harmonicSum n)
    (hu : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ≤ 1)
    (hxy : x < y) (ha : harmonicSum n*x ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ harmonicSum n*(y-x)) (hd : 0 ≤ d)
    (hd' : harmonicSum n*(y-x) ≤ d ∨ 1 ≤ d*decay (777/1000*b)) :
    |f y-f x| ≤ 1+nearCost a b d := by
  have hn := order_of_nine hh
  have hn' : (250:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hx' : x ≤ 1/2 := by nlinarith [hx.1]
  let h := 1-x/n
  let t := (y-x)/h
  let P := interpolant n (shiftedMass n f x h)
  obtain ⟨hh0,_,hg⟩ := shifted_grid (by omega : 15 ≤ n) hx.1 hx'
  have ht : 0 < t := div_pos (sub_pos.mpr hxy) hh0
  have hl : 249/250 ≤ h := by
    have e : x/n ≤ 1/250 := (div_le_iff₀ hn0).mpr (by linarith)
    unfold h;linarith
  have ht' : t ≤ 1 := by
    have e : x/n ≤ x := (div_le_iff₀ hn0).mpr (by nlinarith [hx.1])
    exact (div_le_one hh0).mpr (by linarith)
  have hh1 : 0 ≤ harmonicSum n := by linarith
  have ha0 := (mul_nonneg hh1 hx.1).trans ha
  have hmin : b ≤ harmonicSum n*t := by
    refine hb'.trans (mul_le_mul_of_nonneg_left ?_ hh1)
    rw [show t = (y-x)/h by rfl,le_div_iff₀ (show 0 < h from hh0)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hxy.le)
      (sub_le_self _ (div_nonneg hx.1 hn0.le))
  have hmax : harmonicSum n*t ≤ (250/249)*d ∨ 1 ≤ d*decay (777/1000*b) := by
    rcases hd' with hl'|hr
    · left
      unfold t
      rw [← mul_div_assoc,div_le_iff₀ (show 0 < h from hh0)]
      linarith only [hl',mul_le_mul_of_nonneg_left hl hd]
    · exact Or.inr hr
  have hc := envelope_nonneg hb hd
  have ht₀ := priced_scale (H.translated_grid hh0 hg) hh ht ht' hb hmin
  have he : x+h*t=y := by unfold t; rw [mul_div_cancel₀ _ (show h ≠ 0 from hh0.ne')]; ring
  change |f (x+h*t) - (derivative P).eval t / h -
    phi n t * (f (x+h*0) - (derivative P).eval 0 / h)| ≤ _ at ht₀
  rw [he,mul_zero,add_zero] at ht₀
  have ht₁ : |((derivative P).eval t - phi n t*(derivative P).eval 0)/h| ≤ (1122/1000)*a*envelope b d := by
    rw [abs_div,abs_of_pos (show 0 < h from hh0),div_le_iff₀ (show 0 < h from hh0)]
    have hq := short_grid hh ⟨ht.le,ht'⟩ hb hmin hmax
    refine (variation_cost H hh hu hx (by positivity) hq).trans ?_
    linarith only [mul_le_mul_of_nonneg_left ha hc,
      mul_le_mul_of_nonneg_left hl (mul_nonneg ha0 hc),mul_nonneg ha0 hc]
  have ht₂ : |(1-phi n t)*f x| ≤ 1-phi n t := by
    have hpos := sub_nonneg.mpr (phi_range n ⟨ht.le,ht'⟩).2
    rw [abs_mul,abs_of_nonneg hpos]
    exact mul_le_of_le_one_right hpos (hu x ⟨hx.1,by linarith⟩)
  have heq : f y-f x = (f y - (derivative P).eval t / h -
      phi n t * (f x - (derivative P).eval 0 / h)) +
      ((derivative P).eval t - phi n t*(derivative P).eval 0)/h - (1-phi n t)*f x := by ring
  rw [heq]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  unfold nearCost
  linarith only [ht₀,ht₁,ht₂]

end Whitney.Maximum
