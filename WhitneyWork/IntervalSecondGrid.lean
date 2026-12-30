import WhitneyLean
import WhitneyWork.IntervalRemainder

/-! Appendix B. Evaluation at an arbitrary node of the variable grid. -/
open scoped Interval
open Set MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow.TwoGrids

variable {n i j : ℕ} {f : ℝ → ℝ} {a b z r : ℝ}

theorem diagonal (hj : j ≤ n) (p : ℕ → ℝ) :
    pairing n p (factor n j) = p j / coeff n j := by
  have hc := factor_diagonal hj
  have hh : coeff n j ≠ 0 := left_ne_zero_of_mul_eq_one hc
  rw [pairing,Finset.sum_eq_single j]
  · apply (eq_div_iff hh).mpr
    rw [mul_assoc,mul_comm (factor n j j),hc,mul_one]
  · exact fun i _ hi => by rw [factor_zero hj (Ne.symm hi),mul_zero]
  · exact fun h => False.elim (h (Finset.mem_range.mpr (by omega)))

theorem value (H : ZeroMeans n f) (hj : j ≤ n) (hz : 0 < z) (hu : z ≤ j) :
    potential n f z (tangent n) j = f z - row n f (z/j) j / coeff n j := by
  have hpos := hz.trans_le hu
  have hs := div_pos hz hpos
  have hc : coeff n j ≠ 0 := left_ne_zero_of_mul_eq_one (factor_diagonal hj)
  have he := H.transpose_row hs ((div_le_one hpos).mpr hu) (factor n j)
  rw [diagonal hj,diagonal hj,mul_div_cancel₀ _ hpos.ne',mul_div_cancel_left₀ _ hc] at he
  have hp : pairing n (mass n f (z/j)) (tangent n j) =
      (j:ℝ) * pairing n (mass n f (z/j)) (dd n (factor n j)) := by
    simp only [pairing,tangent,Finset.mul_sum,mul_left_comm (j:ℝ)]
  rw [potential,hp,he,←mul_assoc,mul_div_cancel₀ _ hpos.ne',mul_div_cancel_left₀ _ hz.ne']

theorem rescale (hz : 0 < z) (ha : z ≤ a) (hb : a ≤ b)
    {p : ℝ → ℝ}
    (hc : ∀ t : ℝ, 0 < t → ContinuousOn (fun v => p (t/v)) (Icc t 1)) :
    ContinuousOn (fun v => p (z/v)) (Icc a b) := by
  have hp := (hz.trans_le ha).trans_le hb
  have hq : MapsTo (fun v => v/b) (Icc a b) (Icc (z/b) 1) :=
    fun v hv => ⟨div_le_div_of_nonneg_right (ha.trans hv.1) hp.le,(div_le_one hp).mpr hv.2⟩
  apply ((hc (z/b) (div_pos hz hp)).comp (continuousOn_id.div_const b) hq).congr
  intro v _
  simp [div_div_div_cancel_right₀ hp.ne']

theorem av_cont (H : ZeroMeans n f) (hz : 0 < z) (ha : z ≤ a) (hb : a ≤ b)
    (hi : i ≤ n) : ContinuousOn (fun v => row n f (z/v) i) (Icc a b) :=
  rescale (p:=fun s => row n f s i) hz ha hb (fun _ ht => H.row_cont ht hi)

theorem val_cont (H : ZeroMeans n f) (hz : 0 < z) (ha : z ≤ a) (hb : a ≤ b) :
    ContinuousOn (potential n f z (tangent n)) (Icc a b) := by
  unfold potential pairing
  refine ContinuousOn.div_const (continuousOn_finsetSum _ ?_) _
  intro i hi
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc := rescale (p:=fun s => mass n f s i) hz ha hb (fun _ ht => H.mass_cont ht hi')
  exact hc.mul (tangent_cont n i).continuousOn

theorem raw_cont (H : ZeroMeans n f) (hz : 0 < z) (ha : z ≤ a) (hb : a ≤ b) :
    ContinuousOn (weightedRow n f z (tangent n)) (Icc a b) := by
  unfold weightedRow pairing
  have hw : ContinuousOn (fun v => -(1/v^2)) (Icc a b) := by
    refine ContinuousOn.neg (ContinuousOn.div continuousOn_const (continuousOn_id.pow 2) ?_)
    exact fun _ hv => pow_ne_zero 2 ((hz.trans_le ha).trans_le hv.1).ne'
  apply hw.mul
  refine continuousOn_finsetSum _ fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (av_cont H hz ha hb hi').mul (continuousOn_const.mul (tangent_cont n i).continuousOn)

theorem raw (H : ZeroMeans n f) (hj : j < n) (hz : 0 < z) (hu : z ≤ j) :
    (∫ r in (j:ℝ)..((j+1:ℕ):ℝ), weightedRow n f z (tangent n) r) =
    row n f (z/j) j / coeff n j - row n f (z/(j+1:ℕ)) (j+1) / coeff n (j+1) := by
  have hb : (j:ℝ) ≤ ((j+1:ℕ):ℝ) := by simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb (val_cont H hz hu hb)
    (fun r hr => H.point_diff hz (hu.trans_lt hr.1)) ((raw_cont H hz hu hb).intervalIntegrable_of_Icc hb),
    value H hj hz (hu.trans hb),value H hj.le hz hu]
  ring

end Whitney.Maximum.Flow.TwoGrids
