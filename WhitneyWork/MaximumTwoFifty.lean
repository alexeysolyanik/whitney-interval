import WhitneyLean
import WhitneyWork.MaximumSweep
import WhitneyWork.MaximumExplicit

/-! Twenty-one bands for the moving grid and the fixed grid. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

variable {n : ℕ}

namespace Shift
theorem strip15465 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (15465/10000) := by
  refine sweep_step (1581/10000) (20000/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (by norm_num;exact sweep_end hn)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip11573 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (11573/10000) := by
  refine sweep_step (3191/10000) (15465/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip15465 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip9517 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (9517/10000) := by
  refine sweep_step (3923/10000) (11573/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip11573 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip8066 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (8066/10000) := by
  refine sweep_step (4389/10000) (9517/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip9517 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip6932 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (6932/10000) := by
  refine sweep_step (4753/10000) (8066/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip8066 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip6006 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (6006/10000) := by
  refine sweep_step (5063/10000) (6932/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip6932 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip5205 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (5205/10000) := by
  refine sweep_step (5318/10000) (6006/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip6006 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip4491 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (4491/10000) := by
  refine sweep_step (5536/10000) (5205/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip5205 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip3844 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (3844/10000) := by
  refine sweep_step (5725/10000) (4491/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip4491 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip3256 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (3256/10000) := by
  refine sweep_step (5891/10000) (3844/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip3844 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip2723 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (2723/10000) := by
  refine sweep_step (6037/10000) (3256/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip3256 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip2243 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (2243/10000) := by
  refine sweep_step (6163/10000) (2723/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip2723 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip1816 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (1816/10000) := by
  refine sweep_step (6273/10000) (2243/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip2243 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip1441 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (1441/10000) := by
  refine sweep_step (6367/10000) (1816/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip1816 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip1116 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (1116/10000) := by
  refine sweep_step (6447/10000) (1441/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip1441 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip838 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (838/10000) := by
  refine sweep_step (6514/10000) (1116/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip1116 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip603 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (603/10000) := by
  refine sweep_step (6569/10000) (838/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip838 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip406 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (406/10000) := by
  refine sweep_step (6615/10000) (603/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip603 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip243 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (243/10000) := by
  refine sweep_step (6653/10000) (406/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip406 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip109 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (109/10000) := by
  refine sweep_step (6683/10000) (243/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip243 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

theorem strip0 (hn : 250 ≤ n) (hh : harmonicSum n ≤ 9) : Sweep n (0/10000) := by
  refine sweep_step (6708/10000) (109/10000) hn hh (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip109 hn hh)
  · norm_num [nearCost,allowance,loss,decay,max_def]
  · norm_num [awayCost,allowance,loss,decay,max_def]

end Shift

theorem firstCell_250 (hn : 250 ≤ n) : FirstCell n := by
  rcases le_total 9 (harmonicSum n) with hh|hh
  · exact firstCell_nine hh
  intro f H hu x hx y hy
  rw [radius,ite_eq_right (by omega : ¬ n < 25)]
  apply (le_abs_self _).trans
  have ht := Shift.strip0 hn hh f H hu
  have h0 : 0 ≤ harmonicSum n := by linarith [(harmonic_large hn).1]
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm]
    have hb := ht x y hx h hy.2 (by rw [zero_div]; exact mul_nonneg h0 (sub_nonneg.mpr h.le))
    linarith only [hb]
  · rw [h];norm_num
  · have hb := ht y x hy h hx.2 (by rw [zero_div]; exact mul_nonneg h0 (sub_nonneg.mpr h.le))
    linarith only [hb]

theorem upper_250 (hn : 250 ≤ n) : W n ≤ ENNReal.ofReal (642124/1000000) :=
  upper_of_firstCell (by omega) (firstCell_250 hn)

theorem from_250 (hn : 250 ≤ n) : W n < W 3 := compare (upper_250 hn)

theorem outside_middle (hn : 0 < n) (hr : n ≤ 8 ∨ 250 ≤ n) :
    W n ≤ W 3 ∧ (n ≠ 3 → W n < W 3) := by
  rcases hr with h|h
  · exact ⟨through_eight hn h,through_eight_strict hn h⟩
  · exact ⟨(from_250 h).le,fun _ => from_250 h⟩

theorem maximum_of_cell_9_249
    (hm : ∀ k : ℕ, 9 ≤ k → k ≤ 249 → FirstCell k) (hn : 0 < n) :
    W n ≤ W 3 ∧ (n ≠ 3 → W n < W 3) := by
  apply max_of_firstCell _ hn
  intro k hk
  rcases le_or_gt k 249 with h|h
  · exact hm k hk h
  · exact firstCell_250 h

end Whitney.Maximum
