import WhitneyLean
import WhitneyWork.IntervalGridChange

/-! The grid approximation error on the whole interval [k,m]. -/
open Set MeasureTheory Whitney.Kryakin
open scoped Interval
noncomputable section
namespace Whitney.Maximum.Flow.Node

variable {n m k W h i M w D E : ℕ} {f : ℝ → ℝ} {a b : ℝ}

def gap (n m k W M : ℕ) (f : ℝ → ℝ) (v : ℝ) :=
  integrand n m k W f v - M*signal n m f v

theorem gap_cont (H : Normalized n f) (hm : 0 < m) (hk : 0 < k) (W M : ℕ) :
    ContinuousOn (gap n m k W M f) (Icc k m) :=
  (integrand_cont H hm hk W).sub
    (continuousOn_const.mul ((signal_cont H hm).mono (Icc_subset_Icc_left (Nat.cast_nonneg _))))

theorem gap_one (H : Normalized n f) (hn : 9 ≤ n) (hm : 0 < m) (hk : 0 < k)
    (hi : k*64 ≤ i) (hl : i+1 ≤ 64*m) (hc : goodError n k W M i E = true) :
    |∫ v in edge i..edge (i+1), gap n m k W M f v| ≤ (E:ℝ)/64 := by
  have he : edge (i+1)-edge i=1/64 := by unfold edge;push_cast;ring
  have e : edge i ≤ edge (i+1) := by linarith
  have hu : edge (i+1) ≤ m := (div_le_iff₀ (by norm_num : (0:ℝ)<64)).mpr
    (by rw [mul_comm];exact_mod_cast hl)
  have hv := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := gap n m k W M f) (a := edge i) (b := edge (i+1)) (C := (E:ℝ)) (by
    intro x hx
    rw [uIoc_of_le e] at hx
    rw [Real.norm_eq_abs,gap,integrand,← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (signal_bound H hm
      ⟨le_trans (show 0 ≤ edge i by unfold edge; positivity) hx.1.le,hx.2.trans hu⟩)).trans
        (error_spec hn hk hi hc ⟨hx.1.le,hx.2⟩))
  rw [Real.norm_eq_abs,he,abs_of_pos (by norm_num : (0:ℝ)<1/64)] at hv
  linarith

theorem gap_unit (H : Normalized n f) (hn : 9 ≤ n) (hm : 0 < m) (hk : 0 < k)
    (hh : k ≤ h) (hle : h+1 ≤ m) (hc : validStrip n k W h M w = true) :
    |(∫ v in (h:ℝ)..((h:ℝ)+1), integrand n m k W f v) -
        M*meanDifference n f 0 (h/m) 0 (((h+1:ℕ):ℝ)/m)| ≤ (errSum w 64:ℝ)/64 := by
  have lo : (k:ℝ) ≤ h := by exact_mod_cast hh
  have hi : (h:ℝ)+1 ≤ m := by exact_mod_cast hle
  have pos : (h:ℝ) ≤ h+1 := by linarith
  let G := gap n m k W M f
  have bound (j : ℕ) (hj : j ≤ 64) :
      |∫ v in (h:ℝ)..edge (64*h+j), G v| ≤ (errSum w j:ℝ)/64 := by
    induction j with
    | zero =>
      rw [show edge (64*h+0) = (h:ℝ) by unfold edge;push_cast;ring,intervalIntegral.integral_same]
      simp [errSum]
    | succ j ih =>
      have he := gap_one H hn hm hk (by omega : k*64 ≤ 64*h+j)
         (by omega : 64*h+j+1 ≤ 64*m) (all_spec hc j hj)
      have a : (h:ℝ) ≤ edge (64*h+j) := by unfold edge;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j]
      have b : edge (64*h+j) ≤ edge (64*h+j+1) := by unfold edge;push_cast;linarith
      have c : edge (64*h+j+1) ≤ m := by
        unfold edge;push_cast;linarith [show (j:ℝ)+1≤64 by exact_mod_cast hj]
      have cg := gap_cont H hm hk W M
      rw [← Nat.add_assoc,← intervalIntegral.integral_add_adjacent_intervals
        ((cg.mono (Icc_subset_Icc lo (b.trans c))).intervalIntegrable_of_Icc a)
        ((cg.mono (Icc_subset_Icc (lo.trans a) c)).intervalIntegrable_of_Icc b),
        errSum,Nat.cast_add,add_div]
      exact (abs_add_le _ _).trans (add_le_add (ih (by omega)) he)
  have e := bound 64 le_rfl
  change |∫ v in (h:ℝ)..edge (64*h+64), integrand n m k W f v - M*signal n m f v| ≤ _ at e
  rw [show edge (64*h+64) = (h:ℝ)+1 by unfold edge;push_cast;ring,
    intervalIntegral.integral_sub
      (((integrand_cont H hm hk W).mono (Icc_subset_Icc lo hi)).intervalIntegrable_of_Icc pos)
      ((((signal_cont H hm).mono (Icc_subset_Icc (Nat.cast_nonneg h) hi)).intervalIntegrable_of_Icc pos).const_mul _),
    intervalIntegral.integral_const_mul,mean_signal H hm hle] at e
  exact e

def approx (n m : ℕ) (f : ℝ → ℝ) : ℕ → List (ℕ × ℕ) → ℝ
  | _, [] => 0
  | h, (M,_)::rest => M*meanDifference n f 0 (h/m) 0 (((h+1:ℕ):ℝ)/m)+approx n m f (h+1) rest

theorem gap_sum (H : Normalized n f) (hn : 9 ≤ n) (hm : 0 < m) (hk : 0 < k)
    {data : List (ℕ × ℕ)} (hh : k ≤ h) (hl : h+data.length = m)
    (hc : okAll n k W h data = true) :
    |(∫ v in (h:ℝ)..m, integrand n m k W f v)-approx n m f h data| ≤
      (errorAll data:ℝ)/64 := by
  induction data generalizing h with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hl
    subst h
    simp [approx,errorAll]
  | cons p data ih =>
    obtain ⟨M,w⟩ := p
    rw [okAll,Bool.and_eq_true] at hc
    rw [List.length_cons] at hl
    have a := gap_unit H hn hm hk hh (by omega : h+1 ≤ m) hc.1
    have b := ih (h:=h+1) (by omega) (by omega) hc.2
    have cv := integrand_cont H hm hk W
    have lo : (k:ℝ) ≤ h := by exact_mod_cast hh
    have hi : (h:ℝ)+1 ≤ m := by exact_mod_cast (show h+1 ≤ m by omega)
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((cv.mono (Icc_subset_Icc lo hi)).intervalIntegrable_of_Icc
          (by linarith : (h:ℝ) ≤ h+1))
        ((cv.mono (Icc_subset_Icc_left (show (k:ℝ)≤h+1 by linarith))).intervalIntegrable_of_Icc hi),
        approx,add_sub_add_comm,errorAll,Nat.cast_add (errSum w 64),add_div (↑(errSum w 64):ℝ)]
    rw [Nat.cast_add,Nat.cast_one] at b
    exact (abs_add_le _ _).trans (add_le_add a b)

end Whitney.Maximum.Flow.Node
