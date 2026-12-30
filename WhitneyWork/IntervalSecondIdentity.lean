import WhitneyLean
import WhitneyWork.IntervalSecondGrid

/-! The density in the two-grid identity. The two central intervals use
the original interpolant. The rest subtract its middle component. -/
open scoped Interval
open Set MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow.TwoGrids

variable {n i j : ℕ} {f : ℝ → ℝ} {a b z r : ℝ}

def corrected (n : ℕ) (f : ℝ → ℝ) (z r : ℝ) :=
  remainderSum n f z (pointKernel n) r - kernelTerm n f z r

def atMiddle (n j : ℕ) : Prop := j = middle n ∨ j+1 = middle n
instance (n j : ℕ) : Decidable (atMiddle n j) := by unfold atMiddle; infer_instance

def density (n j : ℕ) (f : ℝ → ℝ) (z : ℝ) :=
  if atMiddle n j then weightedRow n f z (tangent n) else corrected n f z

theorem vanishes (hj : 0 < j) (hn : j ≤ n) (h : j ≠ middle n) : phi n j = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,mem_indices.mpr ⟨hj,hn⟩⟩)
    (sub_eq_zero.mpr (div_self (by positivity : (j:ℝ) ≠ 0)).symm)

theorem corrected_cont (H : ZeroMeans n f) (hz : 0 < z) (ha : z ≤ a) (hb : a ≤ b) :
    ContinuousOn (corrected n f z) (Icc a b) := by
  have hd := rescale (p:=fun s => diff n s f 0) hz ha hb (fun _ ht => H.diff_cont ht)
  unfold corrected remainderSum kernelTerm
  refine ContinuousOn.sub ?_ ((psi_cont n).continuousOn.mul hd)
  change ContinuousOn (fun v => ∑ i ∈ indices n, slope n i * (pointKernel n i v * row n f (z/v) i)) (Icc a b)
  refine continuousOn_finsetSum _ fun i hi => ?_
  exact continuousOn_const.mul ((pointKernel_cont n i).continuousOn.mul
    (av_cont H hz ha hb (mem_indices.mp hi).2))

theorem density_cont (H : ZeroMeans n f) (hz : 0 < z) (ha : z ≤ a) (hb : a ≤ b) (j : ℕ) :
    ContinuousOn (density n j f z) (Icc a b) := by
  unfold density
  split
  · exact raw_cont H hz ha hb
  · exact corrected_cont H hz ha hb

theorem identity (H : ZeroMeans n f) (hj : j < n) (hz : 0 < z) (hu : z ≤ j) :
    (∫ r in (j:ℝ)..((j+1:ℕ):ℝ), density n j f z r) -
    row n f (z/j) j / coeff n j + row n f (z/(j+1:ℕ)) (j+1) / coeff n (j+1) = 0 := by
  have hb : (j:ℝ) ≤ ((j+1:ℕ):ℝ) := by simp
  by_cases hm : atMiddle n j
  · simp only [density,ite_eq_left hm,raw H hj hz hu]
    ring
  have hp : 0 < j := by exact_mod_cast hz.trans_le hu
  have h₀ := vanishes hp hj.le (fun e => hm (Or.inl e))
  have h₁ := vanishes (Nat.succ_pos j) hj (fun e => hm (Or.inr e))
  let V := fun r => pointPotential n f z r + phi n r * f 0
  have hc : ContinuousOn V (Icc (j:ℝ) ((j+1:ℕ):ℝ)) :=
    ((val_cont H hz hu hb).add ((phi_smooth n).continuous.continuousOn.mul
      ((av_cont H hz hu hb (Nat.zero_le n)).sub continuousOn_const))).add
      ((phi_smooth n).continuous.continuousOn.mul continuousOn_const)
  have hd (r : ℝ) (hr : r ∈ Ioo (j:ℝ) ((j+1:ℕ):ℝ)) :
      HasDerivAt V (corrected n f z r) r := by
    have hg := ((phi_smooth n).differentiable one_ne_zero r).hasDerivAt
    convert (H.scale_point_diff hz (hu.trans_lt hr.1)).fun_add (hg.mul_const (f 0)) using 1
    unfold corrected kernelTerm psi
    ring
  simp only [density,ite_eq_right hm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hc hd
    ((corrected_cont H hz hu hb).intervalIntegrable_of_Icc hb)]
  simp only [V,pointPotential,h₀,h₁,zero_mul,add_zero,value H hj hz (hu.trans hb),value H hj.le hz hu]
  ring

end Whitney.Maximum.Flow.TwoGrids
