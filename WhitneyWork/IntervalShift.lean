import WhitneyLean
import WhitneyWork.IntervalDilation

/-! Initial ordinate on the shifted grid and separation of the two sources
of error for a pair of arguments. -/
open scoped Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

open Shift
variable {n : ℕ} {f : ℝ → ℝ} {a b d x y t c : ℝ}

theorem first_gain (H : Normalized n f) (hn : 1 ≤ n) (hd : Fits n 0 x d) (hx : x ≤ d) :
    |fixed n f 0 x d| ≤ 1 - (1-2/(n:ℝ))*x/d := by
  have hp := hd.pos
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hx0 : 0 ≤ x := by simpa using hd.left
  rcases hx0.eq_or_lt with hz | hz
  · simpa [← hz] using H.fixed_bound hd
  have g := hd.shrink hz hx
  have j : Fits n 1 x x := by
    refine ⟨hn,hz,by simp,?_⟩
    simp only [Nat.cast_one,one_mul,sub_self,zero_add]
    have h := g.right
    simp only [Nat.cast_zero,zero_mul,sub_zero] at h
    linarith
  have r := H.adjacent_bound g j
  norm_num at r
  have b : |fixed n f 0 x x| ≤ 2/(n:ℝ) := by
    rw [le_div_iff₀ hn']
    linarith only [r,H.fixed_bound j]
  have u := H.fixed_step_bound hd hz hx
  rw [le_sub_iff_add_le,← mul_le_mul_iff_right₀ hp,mul_add,mul_div_cancel₀ _ hp.ne']
  linarith only [u,mul_le_mul_of_nonneg_left b hz.le]

theorem origin_average (H : Normalized n f) (hd : 0 < d)
    (hg : MapsTo (fun v => x + d*v) (Icc 0 (n:ℝ)) (Icc 0 (n:ℝ))) :
    translated f x d (interpolant n (shiftedMass n f x d)) 0 = fixed n f 0 x d := by
  let P := interpolant n (shiftedMass n f x d)
  let g := translated f x d P
  have G : Normalized n g := H.translated_grid hd hg
  have he : g = fun v => f (d*v+x) - (d⁻¹ • derivative P).eval v := by
    funext v
    unfold g translated
    rw [eval_smul, smul_eq_mul, add_comm x, div_eq_mul_inv, mul_comm _ d⁻¹]
  have hq : (d⁻¹ • derivative P).degree < (n : WithBot ℕ) := by
    apply (degree_smul_le _ _).trans_lt
    by_cases hz : P = 0
    · simp [hz]
    exact (degree_derivative_lt hz).trans_le (interpolant_degree n _)
  have hc : x ∈ Icc (0:ℝ) n := by
    simpa using hg (show (0:ℝ) ∈ Icc 0 (n:ℝ) from ⟨le_rfl,by positivity⟩)
  have hu (j : ℕ) (hj : j ≤ n) : (j:ℝ) ∈ Icc 0 (n:ℝ) :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast hj⟩
  change g 0 = _
  rw [← G.origin_one]
  simp only [row,fixed,Nat.cast_zero,zero_mul,sub_zero]
  rw [meanDifference_eq G.toZeroMeans (fun _ _ => by simp)
      (fun j hj => by simpa using hu j hj),
      meanDifference_eq H.toZeroMeans (fun _ _ => by simpa using hc)
      (fun j hj => by simpa [mul_comm d] using hg (hu j hj))]
  refine intervalIntegral.integral_congr (fun r _ => ?_)
  rw [he,diff_sub_polynomial n _ _ _ hq,diff_comp_affine]
  unfold ray
  congr 1 <;> ring

theorem shift_data (hn : 9 ≤ n) (hx : x ∈ Icc (0:ℝ) (1/2)) :
    0 < h n x ∧ x ≤ h n x ∧
    MapsTo (fun v => x + h n x*v) (Icc 0 (n:ℝ)) (Icc 0 (n:ℝ)) := by
  have hn' : (9:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hu := div_le_self hx.1 (show (1:ℝ) ≤ n by linarith)
  have hh : 0 < h n x := by unfold h; linarith [hx.2]
  refine ⟨hh,by unfold h; linarith [hx.2],?_⟩
  intro v hv
  refine ⟨add_nonneg hx.1 (mul_nonneg hh.le hv.1),?_⟩
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hh.le)).trans_eq ?_
  unfold h
  field_simp
  ring

theorem left_point (H : Normalized n f) (hn : 9 ≤ n) (hx : x ∈ Icc (0:ℝ) (1/2)) :
    |translated f x (h n x) (P n f x) 0| ≤ 1 - (1-2/(n:ℝ))*x/h n x := by
  obtain ⟨hp,hl,hg⟩ := shift_data hn hx
  rw [P,origin_average H hp hg]
  apply first_gain H (by omega) _ hl
  refine ⟨Nat.zero_le _,hp,by simpa using hx.1,?_⟩
  have he := (hg (show (n:ℝ) ∈ Icc 0 (n:ℝ) from ⟨by positivity,le_rfl⟩)).2
  simpa [mul_comm (h n x)] using he

theorem left_pair (H : Normalized n f) (hn : 9 ≤ n) (hx : x ∈ Icc (0:ℝ) (1/2))
    (ht : t ∈ Icc (0:ℝ) 1) (hy : y = x + h n x*t) (site : Site n t c) :
    |f x-f y| ≤ 1 + (|value n f y x - value n f x x| -
      (1-phi n t)*((1-2/(n:ℝ))*x/h n x)) + c := by
  obtain ⟨hp,_,hg⟩ := shift_data hn hx
  let g := translated f x (h n x) (P n f x)
  have G : Normalized n g := H.translated_grid hp hg
  have hl := left_point H hn hx
  change |g 0| ≤ _ at hl
  have hh := sub_nonneg.mpr (phi_range n ht).2
  have he : |(1-phi n t)*g 0| ≤ (1-phi n t)*(1 - (1-2/(n:ℝ))*x/h n x) := by
    rw [abs_mul,abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left hl hh
  have h₀ : g 0 = f x-value n f x x := by simp [g,translated,value,coord]
  have h₁ : g t = f y-value n f y x := by
    simp [g,translated,value,coord,hy,mul_div_cancel_left₀ _ hp.ne']
  have hu := abs_le.mp (site g G)
  have hv := abs_le.mp he
  rw [h₁,h₀] at hu
  rw [h₀] at hv
  have hs := neg_le_abs (value n f y x - value n f x x)
  have hs' := le_abs_self (value n f y x - value n f x x)
  rw [abs_le]
  constructor <;> linarith only [hu,hv,hs,hs']

end Whitney.Maximum.Flow

