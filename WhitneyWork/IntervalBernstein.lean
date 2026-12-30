import WhitneyLean
import WhitneyWork.IntervalComparisons
import WhitneyWork.KryakinBernstein

/-! A rational Bernstein combination preserves order of the ordinates.
The coefficients include the binomial factors. -/
open Set MeasureTheory Whitney.Kryakin
open scoped Interval
noncomputable section
namespace Whitney.Maximum.Flow

variable {N i j : ℕ} {a b x y : ℝ} {w c : ℕ → ℝ}
def basis (N i : ℕ) (x : ℝ) := x^i*(1-x)^(N-i)

theorem basis_cross (hij : i ≤ j) (hj : j ≤ N)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    basis N j x * basis N i y ≤ basis N i x * basis N j y := by
  let k := j-i
  have he : x*(1-y) ≤ y*(1-x) := by linarith
  have h₀ := sub_nonneg.mpr hx.2
  have h₁ := sub_nonneg.mpr hy.2
  have ht := pow_le_pow_left₀ (mul_nonneg hx.1 h₁) he k
  have hu := mul_le_mul_of_nonneg_left ht
      (show 0 ≤ x^i*y^i*(1-x)^(N-j)*(1-y)^(N-j) by
        have := hx.1
        have := hy.1
        positivity)
  rw [mul_pow,mul_pow y (1-x) k] at hu
  unfold basis
  rw [show N-i=N-j+k by unfold k;omega,pow_add (1-x),pow_add (1-y),
      show x^j=x^i*x^k by rw [←pow_add,show i+k=j by unfold k;omega],
      show y^j=y^i*y^k by rw [←pow_add,show i+k=j by unfold k;omega] ]
  linarith only [hu]

def ratio (N : ℕ) (w c : ℕ → ℝ) (x : ℝ) :=
  bernValue N (fun i => c i * w i) x / bernValue N w x

def Positive (N : ℕ) (w : ℕ → ℝ) := ∀ i ≤ N, 0 < w i

theorem denom_pos (hw : Positive N w) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < bernValue N w x := by
  have h₀ := hx.1
  have h₁ := sub_nonneg.mpr hx.2
  refine Finset.sum_pos' (fun i hi => ?_) ?_
  · have := hw i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    positivity
  rcases hx.2.eq_or_lt with h|h
  · exact ⟨N,Finset.mem_range.mpr (by omega),by simpa [h] using hw N le_rfl⟩
  · have hu := sub_pos.mpr h
    exact ⟨0,Finset.mem_range.mpr (by omega),by simpa using mul_pos (hw 0 (Nat.zero_le _)) (pow_pos hu N)⟩

theorem ratio_smooth (hw : Positive N w) (c : ℕ → ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    DifferentiableAt ℝ (ratio N w c) x := by
  have h (z : ℕ → ℝ) : Differentiable ℝ (bernValue N z) := by
    unfold bernValue
    fun_prop
  exact (h _ _).div (h _ _) (denom_pos hw hx).ne'

theorem crossed (hw : Positive N w) (hc : Monotone c)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y)
    (hi : i ≤ N) (hj : j ≤ N) :
    0 ≤ w i*w j*((c j-c i)*(basis N i x*basis N j y-basis N j x*basis N i y)) := by
  apply mul_nonneg (mul_pos (hw i hi) (hw j hj)).le
  rcases le_total i j with h|h
  · exact mul_nonneg (sub_nonneg.mpr (hc h)) (sub_nonneg.mpr (basis_cross h hj hx hy hxy))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hc h))
      (sub_nonpos.mpr (basis_cross h hi hx hy hxy))

theorem ratio_mono (hw : Positive N w) (hc : Monotone c) :
    MonotoneOn (ratio N w c) (Icc 0 1) := by
  intro x hx y hy hxy
  unfold ratio
  rw [div_le_div_iff₀ (denom_pos hw hx) (denom_pos hw hy)]
  let K := Finset.range (N+1)
  let d := fun i j => (c j*w j * basis N j y)*(w i * basis N i x) -
      (c i*w i * basis N i x)*(w j * basis N j y)
  have he : 0 ≤ ∑ i ∈ K, ∑ j ∈ K, (d i j + d j i) := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    have ht := crossed hw hc hx hy hxy (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
       (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    unfold d
    linarith only [ht]
  simp only [Finset.sum_add_distrib] at he
  rw [Finset.sum_comm (f := fun i j => d j i)] at he
  have e : (0:ℝ) ≤ ∑ i ∈ K, ∑ j ∈ K, d i j := by linarith only [he]
  simp only [d,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum] at e
  exact sub_nonneg.mp e

theorem ratio_end (hw : Positive N w) (c : ℕ → ℝ) :
    ratio N w c 0 = c 0 ∧ ratio N w c 1 = c N := by
  have left (f : ℕ → ℝ) : bernValue N f 0 = f 0 := by
    rw [bernValue,Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
    · simp
  have right (f : ℕ → ℝ) : bernValue N f 1 = f N := by
    rw [bernValue,Finset.sum_eq_single N]
    · simp
    · intro i hi h
      have hh := Finset.mem_range.mp hi
      simp [zero_pow (show N-i ≠ 0 by omega)]
    · simp
  unfold ratio
  rw [left,left,right,right,mul_div_cancel_right₀ _ (hw 0 (Nat.zero_le _)).ne',
    mul_div_cancel_right₀ _ (hw N le_rfl).ne']
  exact ⟨rfl,rfl⟩

end Whitney.Maximum.Flow
