import WhitneyLean
import WhitneyWork.MaximumInside

/-! A polynomial of degree seven joins the two centres on the end intervals. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum


variable {n : ℕ} {f : ℝ → ℝ} {a b d x : ℝ}

def blend (t : ℝ) : ℝ := t^4*(35-84*t+70*t^2-20*t^3)

theorem blend_flip (t : ℝ) : blend (1-t) = 1-blend t := by unfold blend; ring

theorem blend_nonneg (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ blend x := by
  have hh : blend x =
      x^7+7*x^6*(1-x)+21*x^5*(1-x)^2+35*x^4*(1-x)^3 := by unfold blend;ring
  rw [hh]
  have h := hx.1
  have h' := sub_nonneg.mpr hx.2
  positivity

theorem blend_mem (hx : x ∈ Icc (0:ℝ) 1) : blend x ∈ Icc (0:ℝ) 1 := by
  have h := blend_nonneg (x := 1-x) ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  rw [blend_flip] at h
  exact ⟨blend_nonneg hx, by linarith⟩

theorem blend_le (hx : x ∈ Icc (0:ℝ) 1) : blend x ≤ x^4*(35-14*x) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ x^4)
  nlinarith [hx.1,hx.2,pow_nonneg hx.1 3]

theorem blend_nine (hx : x ∈ Icc (0:ℝ) 1) (hu : x ≤ 1/9) :
    blend x ≤ 45/10000 := by
  rcases le_or_gt x (1/10) with h|h
  · have hh := pow_le_pow_left₀ hx.1 h 4
    exact (blend_le hx).trans (by nlinarith [pow_nonneg hx.1 5])
  have hh := pow_le_pow_left₀ hx.1 hu 4
  have ht := pow_le_pow_left₀ hx.1 hu 2
  have hz : 35-84*x+70*x^2-20*x^3 ≤ 28 := by linarith [pow_nonneg hx.1 3]
  exact (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ x^4)).trans (by linarith)

theorem blend_later (hx : x ∈ Icc (0:ℝ) 1) (hu : x ≤ 1/25) :
    blend x ≤ 9/100000 := by
  have hh := pow_le_pow_left₀ hx.1 hu 4
  exact (blend_le hx).trans (by nlinarith [pow_nonneg hx.1 5])

def joiner (a b : ℝ) : ℝ[X] :=
  C a + C (b-a) * (C 35*X^4 + C (-84)*X^5 + C 70*X^6 + C (-20)*X^7)

theorem joiner_eval (a b x : ℝ) : (joiner a b).eval x = a+(b-a)*blend x := by
  simp only [joiner,blend,eval_add,eval_C,eval_mul,eval_pow,eval_X]
  ring

theorem joiner_flip (a b x : ℝ) :
    (joiner b a).eval (1-x) = (joiner a b).eval x := by
  rw [joiner_eval,joiner_eval,blend_flip];ring

theorem joiner_degree (a b : ℝ) : (joiner a b).natDegree ≤ 7 := by
  unfold joiner
  refine natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans ?_)
  repeat' first | apply natDegree_add_le_of_degree_le
                | exact (natDegree_C_mul_le _ _).trans (by simp)

theorem joiner_bound (ha : |a| ≤ 903/2500) (hb : |b| ≤ 903/2500)
    (hx : x ∈ Icc (0:ℝ) 1) : |(joiner a b).eval x| ≤ 903/2500 := by
  have ht := blend_mem hx
  have h := sub_nonneg.mpr ht.2
  rw [joiner_eval,show a+(b-a)*blend x = (1-blend x)*a+blend x*b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg h]
  linarith only [mul_le_mul_of_nonneg_left ha h, mul_le_mul_of_nonneg_left hb ht.1]

def radius (n : ℕ) : ℝ := if n < 25 then 6388/10000 else 64205/100000

theorem end_price (hn : 9 ≤ n) (hx : x ∈ Icc (0:ℝ) 1) (ht : n*x ≤ 1) :
    radius n + (2*(903/2500))*blend x ≤ 642124/1000000 := by
  unfold radius
  split_ifs with h
  · have h9 : (9:ℝ) ≤ n := by exact_mod_cast hn
    have hu : x ≤ 1/9 := by nlinarith [hx.1]
    linarith [blend_nine hx hu]
  · have hl : (25:ℝ) ≤ n := by exact_mod_cast (not_lt.mp h)
    have hu : x ≤ 1/25 := by nlinarith [hx.1]
    linarith [blend_later hx hu]

theorem joiner_at (hn : 9 ≤ n) (ha : |a| ≤ 903/2500) (hb : |b| ≤ 903/2500)
    (hx : x ∈ Icc (0:ℝ) 1) (ht : n*x ≤ 1) {v : ℝ} (hv : |v-a| ≤ radius n) :
    |v-(joiner a b).eval x| ≤ 642124/1000000 := by
  have hp := end_price hn hx ht
  rw [joiner_eval,← sub_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (blend_nonneg hx)]
  have he : |b-a| ≤ 2*(903/2500) := (abs_sub _ _).trans (by linarith)
  linarith only [hp,hv,mul_le_mul_of_nonneg_right he (blend_nonneg hx)]

end Whitney.Maximum
