import WhitneyLean
import WhitneyWork.IntervalTransport
import WhitneyWork.IntervalLocal

/-! The three scalar comparisons giving oscillation on the first unit
interval. The constants for the interior and for the join are already
available in MaximumReduction. -/
open scoped Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

open Shift
variable {n : ℕ} {f : ℝ → ℝ} {a b d x y t u c : ℝ}

def cap : ℝ := 12776/10000

/-- Input for the moving grid, in the coordinates of the first unit interval. -/
def moving (n : ℕ) (u t : ℝ) :=
  ∃ (F : ℝ → ℝ) (c : ℝ), Differentiable ℝ F ∧ slope_test n u t F ∧ Site n t c ∧
  ∀ x ∈ Icc (0:ℝ) u, 1 + (inc n t F x / h n x -
    (1-phi n t)*((1-2/(n:ℝ))*x/h n x)) + c ≤ cap

/-- Input for the fixed grid, before majorizing the positive variation. -/
def standing (n : ℕ) (u v t : ℝ) :=
  ∀ x ∈ Icc u v, ∀ y : ℝ, y = x+h n x*t → y ≤ 1 →
    ∃ a b : ℝ, RSite n x a ∧ RSite n y b ∧
      variation n x (y/x) (x*(phi n x - phi n y)) + a + b ≤ cap

/-- The remaining comparisons for a fixed order. Here t is the
relative separation of the two arguments, v is independent of t. -/
def Tests (n : ℕ) :=
  ∃ v c : ℝ, 0 < v ∧ v ≤ 1/2 ∧ (∀ z ∈ Icc v 1, RSite n z c) ∧
    2*phi n v+2*c ≤ cap ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∃ u : ℝ, 0 < u ∧ u ≤ v ∧
    moving n u t ∧ standing n u v t

theorem pair_bound (hn : 9 ≤ n) (input : Tests n) (H : Normalized n f)
    (hf : |f 0| ≤ 1) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    |f x-f y| ≤ cap := by
  obtain ⟨v,d,hv,hv',far,cost,rest⟩ := input
  rcases le_total v x with h | below
  · exact (far_pair (by omega) H hf hv h hxy.le hy far).trans cost
  have hx' : x ∈ Icc (0:ℝ) (1/2) := ⟨hx,below.trans hv'⟩
  let t := (y-x)/h n x
  have hp := (shift_data hn hx').1
  have ht : t ∈ Ioc (0:ℝ) 1 := by
    refine ⟨div_pos (sub_pos.mpr hxy) hp,(div_le_one hp).mpr ?_⟩
    have hu := div_le_self hx (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
    unfold h
    linarith
  have he : y = x+h n x*t := by unfold t; rw [mul_div_cancel₀ _ hp.ne']; ring
  obtain ⟨u,hu,_,near,mid⟩ := rest t ht
  rcases le_total x u with hi|hi
  · obtain ⟨F,c,hf',test,site,limit⟩ := near
    have hb := left_pair H hn hx' ⟨ht.1.le,ht.2⟩ he site
    have hc := sweep H hn hx' ⟨ht.1.le,ht.2⟩ he hi hf' test
    exact hb.trans (le_trans (by linarith only [hc]) (limit x ⟨hx,hi⟩))
  · obtain ⟨a,b,ha,hb,hc⟩ := mid x ⟨hi,below⟩ y he hy
    exact (pair_variation H (hu.trans_le hi) hxy.le hy ha hb).trans hc

theorem first_cell (hn : 9 ≤ n) (input : Tests n) : FirstCell n := by
  intro g H hu x hx y hy
  have hf := hu 0 ⟨le_rfl,by positivity⟩
  have he : cap ≤ 2*radius n := by unfold cap radius; split <;> norm_num
  apply le_trans _ he
  rcases lt_trichotomy x y with h|h|h
  · exact (le_abs_self _).trans (pair_bound hn input H hf hx.1 h hy.2)
  · rw [h,sub_self];norm_num [cap]
  · have hh := pair_bound hn input H hf hy.1 h hx.2
    rw [abs_sub_comm] at hh
    exact (le_abs_self _).trans hh

theorem chain_of_tests {n : ℕ} (bands : ∀ k : ℕ, 9 ≤ k → k ≤ 103 → Tests k)
    (inner : Successive.Sums.Inner) (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  Successive.Sums.rounded_chain_of_local_bounds
    (fun k h l => first_cell h (bands k h l)) inner hn hne

end Whitney.Maximum.Flow

