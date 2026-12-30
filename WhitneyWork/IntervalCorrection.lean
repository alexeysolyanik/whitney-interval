import WhitneyLean
import WhitneyWork.IntervalAverage

/-! The correction from one pair of adjacent grids. -/
open scoped Interval
open Set MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow.TwoGrids

variable {n j i : ℕ} {f w : ℝ → ℝ} {a b t : ℝ}

def eval (n : ℕ) (f : ℝ → ℝ) (t : ℝ) (K : ℕ → ℝ → ℝ) (u : ℝ) :=
  ∑ i ∈ Finset.range (n+1), K i u * observe n f t i u

def change (n j : ℕ) (w : ℝ → ℝ) (i : ℕ) (u : ℝ) :=
  coeff n j * transform w (channel n j i) j (↑(j+1:ℕ)) u -
    (if i=j then dilated w 1 u else 0) +
    if i=j+1 then coeff n j / coeff n (j+1) * dilated w (↑(j+1:ℕ)/j) u else 0

def Regular (n : ℕ) (t : ℝ) (K : ℕ → ℝ → ℝ) :=
  ∀ i ≤ n, ContinuousOn (K i) (Icc t 2)

theorem obs_cont (H : ZeroMeans n f) (ht : 0 < t) (ht' : t ≤ 1) (hi : i ≤ n) :
    ContinuousOn (observe n f t i) (Icc t 2) :=
  component_cont H ht le_rfl (by linarith) hi

theorem dil_cont (ht : 0 < t) (hw : Weight t w) (c : ℝ) :
    ContinuousOn (dilated w c) (Icc t 2) := by
  refine ContinuousOn.div (hw.cont.comp (continuous_id.div_const c)).continuousOn continuousOn_id ?_
  exact fun _ hx => (ht.trans_le hx.1).ne'

theorem change_reg (ht : 0 < t) (hj : 0 < j) (hw : Weight t w) (n : ℕ) :
    Regular n t (change n j w) := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  intro i _
  have h₀ : ContinuousOn (fun u => if i=j then dilated w 1 u else 0) (Icc t 2) := by
    by_cases h : i=j
    · simp only [ite_eq_left h]; exact dil_cont ht hw _
    · simp only [ite_eq_right h]; exact continuousOn_const
  have h₁ : ContinuousOn (fun u => if i=j+1 then coeff n j / coeff n (j+1) *
        dilated w (↑(j+1:ℕ)/j) u else 0) (Icc t 2) := by
    by_cases h : i=j+1
    · simp only [ite_eq_left h]; exact continuousOn_const.mul (dil_cont ht hw _)
    · simp only [ite_eq_right h]; exact continuousOn_const
  unfold change
  refine ContinuousOn.add (ContinuousOn.sub (continuousOn_const.mul
    (transform_cont ht hp (by simp) hw (channel_cont hp n j i))) h₀) h₁

theorem change_eq (hj : j < n) (w f : ℝ → ℝ) (t u : ℝ) :
    eval n f t (change n j w) u =
    coeff n j * (∑ i ∈ Finset.range (n+1),
        transform w (channel n j i) j (↑(j+1:ℕ)) u * observe n f t i u) -
    dilated w 1 u * observe n f t j u +
    coeff n j / coeff n (j+1) * (dilated w (↑(j+1:ℕ)/j) u * observe n f t (j+1) u) := by
  have hi : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  have he : j+1 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  simp only [eval,change,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ite_mul,zero_mul,Finset.sum_ite_eq',ite_true,hi,he,mul_assoc,Finset.mul_sum]

set_option maxHeartbeats 800000 in
theorem change_zero (H : ZeroMeans n f) (hj : 0 < j) (hn : j < n)
    (ht : 0 < t) (ht' : t ≤ 1) (hw : Weight t w) :
    (∫ u in t..2, eval n f t (change n j w) u) = 0 := by
  have hc : (0:ℝ) < j := by exact_mod_cast hj
  have he : (j:ℝ) ≤ ↑(j+1:ℕ) := by simp
  have hd : (↑(j+1:ℕ):ℝ) ≤ 2*j := by exact_mod_cast (show j+1 ≤ 2*j by omega)
  have ht₂ : t ≤ 2 := by linarith
  let c := (↑(j+1:ℕ):ℝ)/j
  let p := observe n f t
  let L := fun u => ∑ i ∈ Finset.range (n+1),
        transform w (channel n j i) j (↑(j+1:ℕ)) u * p i u
  have hp (i : ℕ) (hi : i ≤ n) : ContinuousOn (p i) (Icc t 2) := obs_cont H ht ht' hi
  have hL : ContinuousOn L (Icc t 2) := by
    refine continuousOn_finsetSum _ fun i hi => ?_
    exact (transform_cont ht hc he hw (channel_cont hc n j i)).mul
      (hp _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have eqL : (∫ a in t..1, w a/a * averaged n j f t a) = ∫ u in t..2, L u :=
    finite_transform (k:=channel n j) (g:=p) (s:=Finset.range (n+1))
      ht ht' hc he hd hw (fun i _ => channel_cont hc _ _ _)
      (fun i hi => hp _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have eq₀ := dilate ht ht' hw (le_refl 1) (by norm_num) (hp j hn.le)
  obtain ⟨hl,hu⟩ := stretch hc hd (right_mem_Icc.mpr he)
  have eq₁ := dilate ht ht' hw hl hu (hp _ hn)
  have eq : eval n f t (change n j w) = fun u => coeff n j * L u - dilated w 1 u * p j u +
      (coeff n j / coeff n (j+1)) * (dilated w c u * p (j+1) u) :=
    funext (change_eq hn w f t)
  have hi₀ : ContinuousOn (fun u => dilated w 1 u * p j u) (Icc t 2) := (dil_cont ht hw 1).mul (hp j hn.le)
  have hi₁ : ContinuousOn (fun u => dilated w c u * p (j+1) u) (Icc t 2) := (dil_cont ht hw c).mul (hp _ hn)
  rw [eq]
  have H0 : ContinuousOn (fun u => coeff n j * L u) (Icc t 2) := continuousOn_const.mul hL
  have H1 : ContinuousOn (fun u => coeff n j * L u - dilated w 1 u * p j u) (Icc t 2) := H0.sub hi₀
  have H2 : ContinuousOn (fun u => coeff n j / coeff n (j+1) * (dilated w c u * p (j+1) u))
      (Icc t 2) := continuousOn_const.mul hi₁
  rw [intervalIntegral.integral_add (H1.intervalIntegrable_of_Icc ht₂) (H2.intervalIntegrable_of_Icc ht₂),
    intervalIntegral.integral_sub (H0.intervalIntegrable_of_Icc ht₂)
      (hi₀.intervalIntegrable_of_Icc ht₂),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,←eqL,←eq₀,← eq₁]
  have hwc : ContinuousOn (fun a => w a/a) (Icc t 1) :=
    hw.cont.continuousOn.div continuousOn_id (fun _ hx => (ht.trans_le hx.1).ne')
  have hp₀ : ContinuousOn (fun a => w a/a*p j (1*a)) (Icc t 1) :=
    hwc.mul ((hp j hn.le).comp (continuousOn_const.mul continuousOn_id)
      (fun a ha => by simp only [one_mul]; exact ⟨ha.1,by linarith [ha.2]⟩))
  have hp₁ : ContinuousOn (fun a => w a/a*p (j+1) (c*a)) (Icc t 1) :=
    hwc.mul ((hp _ hn).comp (continuousOn_const.mul continuousOn_id)
      (fun _ ha => stretch_mem ht hc hd (right_mem_Icc.mpr he) ha))
  have hb : (∫ a in t..1, w a/a * averaged n j f t a) =
      (∫ a in t..1, w a/a*p j (1*a))/coeff n j -
      (∫ a in t..1, w a/a*p (j+1) (c*a))/coeff n (j+1) := by
    rw [←intervalIntegral.integral_div,←intervalIntegral.integral_div,
      ←intervalIntegral.integral_sub ((hp₀.div_const _).intervalIntegrable_of_Icc ht')
        ((hp₁.div_const _).intervalIntegrable_of_Icc ht')]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht']
    intro a ha
    simp only [p,c,at_step H hj hn ht ha.1,one_mul,mul_sub,mul_div_assoc]
  rw [hb]
  have h₀ : coeff n j ≠ 0 := left_ne_zero_of_mul_eq_one (factor_diagonal hn.le)
  have h₁ : coeff n (j+1) ≠ 0 := left_ne_zero_of_mul_eq_one (factor_diagonal hn)
  change coeff n j * ((_ : ℝ) / coeff n j -
      (∫ a in t..1, w a/a*p (j+1) (c*a))/coeff n (j+1)) - _ +
      coeff n j/coeff n (j+1)*(∫ a in t..1, w a/a*p (j+1) (c*a)) = 0
  rw [mul_sub,mul_div_cancel₀ _ h₀,div_mul_eq_mul_div,←mul_div_assoc]
  ring

end Whitney.Maximum.Flow.TwoGrids
