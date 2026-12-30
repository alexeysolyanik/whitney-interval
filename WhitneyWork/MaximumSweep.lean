import WhitneyLean
import WhitneyWork.MaximumRenew

open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Shift

variable {n : ℕ} {f : ℝ → ℝ} {a b d x y : ℝ}

theorem anchor (H : Normalized n f) (hn : 250 ≤ n)
    (hu : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) (hy : 0 < y) (hy' : y ≤ 1) :
    |f y-f 0| ≤ 12841/10000 := by
  have hh := priced_scale H hn hy hy' (le_refl 0)
    (mul_nonneg (by linarith [(harmonic_large hn).1]) hy.le)
  have he : |(1-phi n y)*f 0| ≤ 1-phi n y := by
    have hl := sub_nonneg.mpr (phi_range n ⟨hy.le,hy'⟩).2
    rw [abs_mul,abs_of_nonneg hl]
    exact mul_le_of_le_one_right hl (hu 0 ⟨le_rfl,by positivity⟩)
  have h0 : allowance 0 ≤ 281/1000 := by norm_num [allowance,loss,decay]
  rw [show f y-f 0=(f y-phi n y*f 0)-(1-phi n y)*f 0 by ring]
  exact (abs_sub _ _).trans (by linarith only [hh,he,h0])

def nearCost (a b d : ℝ) := allowance b + (41/100)*a*d

theorem near_bound (H : Normalized n f) (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9)
    (hu : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ≤ 1)
    (hxy : x < y) (ha : harmonicSum n*x ≤ a) (ha' : a ≤ 7/10)
    (hb : 0 ≤ b) (hb' : b ≤ harmonicSum n*(y-x)) (hd : harmonicSum n*(y-x) ≤ d) :
    |f y-f x| ≤ 1+nearCost a b d := by
  have hn' : 250 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ := (harmonic_large hn).1
  have hh' : 0 ≤ harmonicSum n := by linarith
  have hx' : x ∈ Icc (0:ℝ) (1/8) := ⟨hx.1,by nlinarith [hx.1]⟩
  let t := coord n y x
  have hx2 : x ≤ 1/2 := by linarith [hx'.2]
  obtain ⟨hh0,_,hg⟩ := shifted_grid (by omega : 15 ≤ n) hx.1 hx2
  have ht : 0 < t := div_pos (sub_pos.mpr hxy) hh0
  have ht' : t ≤ 1 := (coord_range hn ⟨hx.1,hx2⟩ ⟨hxy.le,hy⟩).2.trans hy
  have hmin : b ≤ harmonicSum n*t := by
    refine hb'.trans (mul_le_mul_of_nonneg_left ?_ hh')
    rw [show t = (y-x)/h n x by rfl,le_div_iff₀ (show 0 < h n x from hh0)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hxy.le) (safe hn ⟨hx.1,hx2⟩).2
  have ht₀ := priced_scale (H.translated_grid hh0 hg) hn ht ht' hb hmin
  have he : x+h n x*t=y := by
    change x+h n x*((y-x)/h n x)=y
    rw [mul_div_cancel₀ _ (show h n x ≠ 0 from hh0.ne')];ring
  have eq : coord n x x = 0 := by simp [coord]
  have hv : |f y - value n f y x - phi n t*(f x - value n f x x)| ≤ phi n t+allowance b := by
    change |f (x+h n x*t) - (derivative (P n f x)).eval t / h n x -
      phi n t * (f (x+h n x*0) - (derivative (P n f x)).eval 0 / h n x)| ≤ _ at ht₀
    rw [he,mul_zero,add_zero] at ht₀
    unfold value
    rw [eq]
    exact ht₀
  have ht₁ : |value n f y x - phi n t*value n f x x| ≤ (41/100)*a*d := by
    refine (transport H hn hh hx' ⟨hxy.le,hy⟩ (ha.trans ha')).trans ?_
    have ha0 := (mul_nonneg hh' hx.1).trans ha
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hd (hb.trans hb')
      (by positivity)
  have ht₂ : |(1-phi n t)*f x| ≤ 1-phi n t := by
    have hpos := sub_nonneg.mpr (phi_range n ⟨ht.le,ht'⟩).2
    rw [abs_mul,abs_of_nonneg hpos]
    exact mul_le_of_le_one_right hpos (hu x ⟨hx.1,by linarith⟩)
  rw [show f y-f x = (f y - value n f y x - phi n t*(f x-value n f x x)) +
     (value n f y x-phi n t*value n f x x) - (1-phi n t)*f x by ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  unfold nearCost
  linarith only [hv,ht₁,ht₂]

def Sweep (n : ℕ) (b : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Normalized n f → (∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) →
    ∀ x y : ℝ, x ∈ Icc (0:ℝ) 1 → x < y → y ≤ 1 →
      b ≤ harmonicSum n*(y-x) → |f y-f x| ≤ 12841/10000

theorem sweep_end (hn : 250 ≤ n) : Sweep n 2 := by
  intro f H h x y hx hxy hy hmin
  rcases hx.1.eq_or_lt with he|hx0
  · subst x;exact anchor H hn h hxy hy
  have ha : 0 ≤ harmonicSum n*x :=
    mul_nonneg (by linarith [(harmonic_large hn).1]) hx.1
  have ht : |f y-f x| ≤ 1 + awayCost 0 2 := by
    have hn' : 250 ≤ (n:ℝ) := by exact_mod_cast hn
    have h₁ := priced_scale H hn hx0 hx.2 (le_refl 0) ha
    have h₂ := priced_scale H hn (hx0.trans hxy) hy (by norm_num : (0:ℝ) ≤ 0+2) (by linarith)
    have he := decay_mem (by norm_num : (0:ℝ) ≤ 998/1000*2)
    have hp := phi_price hn hx (le_refl 0) ha
    have hq := (phi_submul n hx.1 hxy.le hy).trans (mul_le_mul_of_nonneg_right
      (phi_price hn (x := y-x) ⟨sub_nonneg.mpr hxy.le,by linarith⟩ (by norm_num) hmin)
      (phi_range n hx).1)
    have hf := paired_bound he hq (h 0 ⟨le_rfl,by positivity⟩) (h x ⟨hx.1,by linarith⟩) h₁ h₂
    unfold awayCost
    linarith only [hf,mul_le_mul_of_nonneg_left hp he.1]
  exact ht.trans (by norm_num [awayCost,allowance,loss,decay,max_def])

theorem sweep_step (a d : ℝ) (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9)
    (ha : 0 < a) (ha' : a ≤ 7/10) (hb : 0 ≤ b)
    (hu : nearCost a b d ≤ 2841/10000) (hv : awayCost a b ≤ 2841/10000)
    (next : Sweep n d) : Sweep n b := by
  intro f H h x y hx hxy hy hmin
  rcases le_total a (harmonicSum n*x) with hl|hl
  · exact (away_bound H hn h hx hxy hy ha hb hl hmin).trans (by linarith)
  rcases le_total (harmonicSum n*(y-x)) d with hr|hr
  · exact (near_bound H hn hh h hx hy hxy hl ha' hb hmin hr).trans (by linarith)
  exact next f H h x y hx hxy hy hr

end Shift
end Whitney.Maximum
