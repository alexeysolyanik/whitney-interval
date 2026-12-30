import WhitneyLean
import WhitneyWork.IntervalStrips

/-! Transform the integral remainder to the grid variable, then integrate
the unweighted difference exactly on an interval of length one. -/
open Set MeasureTheory Whitney.Kryakin
open scoped Interval
noncomputable section
namespace Whitney.Maximum.Flow.Node

variable {n m k W h i : ℕ} {f : ℝ → ℝ} {a b : ℝ}

def signal (n m : ℕ) (f : ℝ → ℝ) (v : ℝ) := diff n (v/m) f 0
def integrand (n m k W : ℕ) (f : ℝ → ℝ) (v : ℝ) := density n k W v * signal n m f v

theorem signal_bound (H : Normalized n f) (hm : 0 < m) (ha : a ∈ Icc (0:ℝ) m) :
    |signal n m f a| ≤ 1 :=
  H.step_zero (div_nonneg ha.1 (Nat.cast_nonneg _))
    ((div_le_one (by positivity : 0 < (m:ℝ))).mpr ha.2)

theorem signal_cont (H : Normalized n f) (hm : 0 < m) :
    ContinuousOn (signal n m f) (Icc 0 m) := by
  unfold signal diff
  refine continuousOn_finsetSum _ (fun j hj => continuousOn_const.mul (H.cont.comp ?_ ?_))
  · fun_prop
  · intro x hx
    have hu := (div_le_one (by positivity : 0 < (m:ℝ))).mpr hx.2
    dsimp only
    rw [zero_add]
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg hx.1 (Nat.cast_nonneg _)),
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hu).trans
        (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj))⟩

theorem integrand_cont (H : Normalized n f) (hm : 0 < m) (hk : 0 < k) (W : ℕ) :
    ContinuousOn (integrand n m k W f) (Icc k m) := by
  have hp (v : ℝ) (hv : v ∈ Icc (k:ℝ) m) : v ≠ 0 :=
    ((show (0:ℝ)<k by positivity).trans_le hv.1).ne'
  exact ((continuousOn_const.mul ((psi_cont n).comp_continuousOn
    (continuousOn_const.div continuousOn_id hp))).div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero _ (hp x hx))).mul
    ((signal_cont H hm).mono (Icc_subset_Icc_left (Nat.cast_nonneg _)))

theorem transform (n W : ℕ) (f : ℝ → ℝ) (hk : 0 < k) (hl : k ≤ m) :
    (∫ v in (k:ℝ)..m, integrand n m k W f v) =
      W * ∫ z in (k:ℝ)/m..1, kernelTerm n f (k/m) z := by
  let F := fun v : ℝ => (k:ℝ)/v
  let F' := fun v : ℝ => -((k:ℝ)/v^2)
  have he : (k:ℝ) ≤ m := by exact_mod_cast hl
  have hp : (0:ℝ)<k := by positivity
  have hc : ContinuousOn F (uIcc (k:ℝ) m) := by
    rw [uIcc_of_le he]
    exact continuousOn_const.div continuousOn_id (fun _ hx => (hp.trans_le hx.1).ne')
  have hd (x : ℝ) (hx : x ∈ Ioo (min (k:ℝ) m) (max (k:ℝ) m)) : HasDerivAt F (F' x) x := by
    have he' := hp.trans (show (k:ℝ)<x from (min_eq_left he) ▸ hx.1)
    convert (hasDerivAt_const x (k:ℝ)).div (hasDerivAt_id' x) he'.ne' using 1
    unfold F'
    ring
  have hi := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := kernelTerm n f (k/m)) hc hd (fun v _ => neg_nonpos.mpr (by positivity))
  rw [show F k=1 from div_self hp.ne',show F m=(k:ℝ)/m from rfl] at hi
  conv_rhs at hi => rw [intervalIntegral.integral_symm]
  have ez := congrArg Neg.neg hi
  rw [neg_neg] at ez
  rw [← ez,← intervalIntegral.integral_neg,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le he] at hv
  have hv' := hp.trans_le hv.1
  have hh : ((k:ℝ)/m)/(k/v) = v/m := by field_simp
  simp only [integrand,density,signal,F,F',Function.comp_apply,kernelTerm,hh]
  ring

theorem mean_signal (H : Normalized n f) (hm : 0 < m) (hh : h+1 ≤ m) :
    (∫ v in (h:ℝ)..((h:ℝ)+1), signal n m f v) =
    meanDifference n f 0 (h/m) 0 (((h+1:ℕ):ℝ)/m) := by
  have aux {q : ℕ} (hq : q ≤ m) (j : ℕ) (hj : j ≤ n) :
      0+j*((q:ℝ)/m) ∈ Icc (0:ℝ) n := by
    have hu := (div_le_one (by positivity : 0 < (m:ℝ))).mpr (show (q:ℝ) ≤ m by exact_mod_cast hq)
    rw [zero_add]
    exact ⟨by positivity,(mul_le_of_le_one_right (Nat.cast_nonneg _) hu).trans
      (by exact_mod_cast hj)⟩
  have e := intervalIntegral.integral_comp_add_left (a:=0) (b:=1) (signal n m f) (h:ℝ)
  rw [add_zero] at e
  rw [← e,meanDifference_eq H.toZeroMeans (aux (by omega : h ≤ m)) (aux hh)]
  refine intervalIntegral.integral_congr (fun v _ => ?_)
  unfold signal ray
  rw [show (h:ℝ)/m+(((h+1:ℕ):ℝ)/m-h/m)*v=((h:ℝ)+v)/m by push_cast;ring]
  simp

end Whitney.Maximum.Flow.Node
