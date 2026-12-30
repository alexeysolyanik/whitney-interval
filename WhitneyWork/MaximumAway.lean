import WhitneyLean
import WhitneyWork.MaximumProfile

/-! A bound obtained by using both the scale identity and |f x| ≤ 1. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

open Real

variable {n : ℕ} {f : ℝ → ℝ} {a b x y t : ℝ}

def decay (x : ℝ) : ℝ := 1/(1+x+x^2/2+x^3/6+x^4/24)

theorem decay_mem (hx : 0 ≤ x) : decay x ∈ Icc (0:ℝ) 1 := by
  unfold decay
  exact ⟨by positivity, (div_le_one (by positivity)).mpr
    (by linarith [sq_nonneg x,pow_nonneg hx 3,pow_nonneg hx 4])⟩

theorem exp_bound (hx : 0 ≤ x) : exp (-x) ≤ decay x := by
  have he := Real.sum_le_exp_of_nonneg hx 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem phi_price (hh : 9 ≤ harmonicSum n) (hx : x ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (ha' : a ≤ harmonicSum n*x) : phi n x ≤ decay (99/100*a) := by
  have he := erase_sum_lower (indices n) (middle n)
  rw [harmonic_indices] at he
  have hs : (99/100)*harmonicSum n ≤ ∑ j ∈ (indices n).erase (middle n), recip j := by
    linarith only [hh,he,middle_large (order_of_nine hh)]
  refine (grid_exponential (s := (indices n).erase (middle n))
    (fun _ hi => (mem_indices.mp (Finset.mem_of_mem_erase hi)).1) hx.2).trans ?_
  exact (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hs hx.1,ha'] :
    -(∑ j ∈ (indices n).erase (middle n), recip j)*x ≤ -(99/100*a))).trans (exp_bound (by positivity))

theorem phi_submul (n : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    phi n y ≤ phi n (y-x)*phi n x := by
  unfold phi omitted
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i hi => unit_factor_nonneg hy
    (mem_indices.mp (Finset.mem_of_mem_erase hi)).1) ?_
  intro i _
  rw [sub_div]
  have ha := div_nonneg hx (Nat.cast_nonneg (α := ℝ) i)
  have he := div_le_div_of_nonneg_right hxy (Nat.cast_nonneg (α := ℝ) i)
  nlinarith

theorem paired_bound {r p q X Y Z u v : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hp : q ≤ r*p) (h₀ : |Z| ≤ 1) (hx : |X| ≤ 1)
    (h₁ : |X-p*Z| ≤ p+u) (h₂ : |Y-q*Z| ≤ q+v) :
    |Y-X| ≤ 1+r*(2*p-1+u)+v := by
  rw [show Y-X = (Y-q*Z) - r*(X-p*Z) - (r*p-q)*Z - (1-r)*X by ring]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (abs_sub _ _) le_rfl)) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hr.1,abs_of_nonneg (sub_nonneg.mpr hp),
    abs_of_nonneg (sub_nonneg.mpr hr.2)]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hr.1,
    mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp),
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr.2)]

def awayCost (a b : ℝ) :=
  decay (99/100*b)*(2*decay (99/100*a)-1+allowance a)+allowance (a+b)

theorem away_bound (H : Normalized n f) (hh : 9 ≤ harmonicSum n)
    (hu : ∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hxy : x < y) (hy : y ≤ 1) (ha : 0 < a) (hb : 0 ≤ b)
    (ha' : a ≤ harmonicSum n*x) (hb' : b ≤ harmonicSum n*(y-x)) :
    |f y-f x| ≤ 1 + awayCost a b := by
  have h0 : 0 < x := by nlinarith
  have hn := order_of_nine hh
  have hn' : 250 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ := priced_scale H hh h0 hx.2 ha.le ha'
  have h₂ := priced_scale H hh (h0.trans hxy) hy (by positivity : 0 ≤ a+b) (by linarith)
  have he := decay_mem (by positivity : 0 ≤ 99/100*b)
  have hp := phi_price hh hx ha.le ha'
  have hq := (phi_submul n hx.1 hxy.le hy).trans (mul_le_mul_of_nonneg_right
    (phi_price hh (x := y-x) ⟨sub_nonneg.mpr hxy.le,by linarith⟩ hb hb') (phi_range n hx).1)
  have hf := paired_bound he hq (hu 0 ⟨le_rfl,by positivity⟩) (hu x ⟨hx.1,by linarith⟩) h₁ h₂
  unfold awayCost
  linarith only [hf,mul_le_mul_of_nonneg_left hp he.1]

end Whitney.Maximum
