import WhitneyLean
import WhitneyWork.MaximumSweep104

/-! Fourteen comparisons suffice after payment of the integral bounds. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Mid

open Shift
variable {n : ℕ}

theorem strip16061 (G : Good n) : Shift.Sweep n (16061/10000) := by
  refine sweep_step (2147/10000) (21500/10000) G (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (by convert sweep_end G using 1;norm_num)
  · norm_num [nearCost,allowance,gain,min_def]
  · norm_num [awayCost,allowance,gain,decay,min_def]

theorem strip14192 (G : Good n) : Shift.Sweep n (14192/10000) := by
  refine sweep_step (2893/10000) (16061/10000) G (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip16061 G)
  · norm_num [nearCost,allowance,gain,min_def]
  · norm_num [awayCost,allowance,gain,decay,min_def]

theorem strip13174 (G : Good n) : Shift.Sweep n (13174/10000) := by
  refine sweep_step (3274/10000) (14192/10000) G (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip14192 G)
  · norm_num [nearCost,allowance,gain,min_def]
  · norm_num [awayCost,allowance,gain,decay,min_def]

theorem strip12467 (G : Good n) : Shift.Sweep n (12467/10000) := by
  refine sweep_step (3527/10000) (13174/10000) G (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip13174 G)
  · norm_num [nearCost,allowance,gain,min_def]
  · norm_num [awayCost,allowance,gain,decay,min_def]

theorem strip11892 (G : Good n) : Shift.Sweep n (11892/10000) := by
  refine sweep_step (3727/10000) (12467/10000) G (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip12467 G)
  · norm_num [nearCost,allowance,gain,min_def]
  · norm_num [awayCost,allowance,gain,decay,min_def]

theorem strip11357 (G : Good n) : Shift.Sweep n (11357/10000) := by
  refine sweep_step (3907/10000) (11892/10000) G (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip11892 G)
  · norm_num [nearCost,allowance,gain,min_def]
  · norm_num [awayCost,allowance,gain,decay,min_def]

theorem strip10795 (G : Good n) : Shift.Sweep n (10795/10000) := by
  refine sweep_step (4091/10000) (11357/10000) G (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip11357 G)
  · norm_num [nearCost,allowance,gain,min_def]
  · norm_num [awayCost,allowance,gain,decay,min_def]

theorem strip10122 (G : Good n) : Shift.Sweep n (10122/10000) := by
  refine sweep_step (4304/10000) (10795/10000) G (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip10795 G)
  · norm_num [nearCost,allowance,gain,min_def]
  · norm_num [awayCost,allowance,gain,decay,min_def]

theorem strip9264 (G : Good n) : Shift.Sweep n (9264/10000) := by
  refine sweep_step (4563/10000) (10122/10000) G (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip10122 G)
  · norm_num [nearCost,allowance,gain,min_def]
  · norm_num [awayCost,allowance,gain,decay,min_def]

theorem strip8233 (G : Good n) : Shift.Sweep n (8233/10000) := by
  refine sweep_step (4857/10000) (9264/10000) G (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip9264 G)
  · norm_num [nearCost,allowance,gain,min_def]
  · norm_num [awayCost,allowance,gain,decay,min_def]

theorem strip7063 (G : Good n) : Shift.Sweep n (7063/10000) := by
  refine sweep_step (5167/10000) (8233/10000) G (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip8233 G)
  · norm_num [nearCost,allowance,gain,min_def]
  · norm_num [awayCost,allowance,gain,decay,min_def]

theorem strip5819 (G : Good n) : Shift.Sweep n (5819/10000) := by
  refine sweep_step (5472/10000) (7063/10000) G (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip7063 G)
  · norm_num [nearCost,allowance,gain,min_def]
  · norm_num [awayCost,allowance,gain,decay,min_def]

theorem strip4585 (G : Good n) : Shift.Sweep n (4585/10000) := by
  refine sweep_step (5748/10000) (5819/10000) G (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (strip5819 G)
  · norm_num [nearCost,allowance,gain,min_def]
  · norm_num [awayCost,allowance,gain,decay,min_def]

theorem first_near {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 4585/10000) :
    nearCost (6734/10000) d d ≤ 2841/10000 := by
  unfold nearCost allowance
  rw [min_eq_left (by linarith : d ≤ 1)]
  unfold gain
  linarith only [mul_le_mul_of_nonneg_right hu hd,hd,
    mul_le_mul_of_nonneg_right hu (pow_nonneg hd 3),pow_nonneg hd 3]

theorem strip_zero (G : Good n) : Shift.Sweep n 0 := by
  intro f H h x y hx hxy hy hmin
  rcases le_total (6734/10000) (harmonicSum n*x) with hl|hl
  · have hh := away_bound H G h hx hxy hy (by norm_num) (le_refl 0) hl hmin
    have hc : awayCost (6734/10000) 0 ≤ 2841/10000 := by
      norm_num [awayCost,allowance,gain,decay,min_def]
    linarith only [hc,hh]
  rcases le_total (harmonicSum n*(y-x)) (4585/10000) with hr|hr
  · have hh := near_bound H G h hx hy hxy hl (by norm_num) hmin le_rfl le_rfl
    linarith only [hh,first_near hmin hr]
  exact strip4585 G f H h x y hx hxy hy hr

end Mid
end Whitney.Maximum
