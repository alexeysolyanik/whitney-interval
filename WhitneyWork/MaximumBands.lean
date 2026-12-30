import WhitneyLean
import WhitneyWork.MaximumClose

/-! Twenty ranges of H*(y-x). Each row compares two elementary rational
majorants, with all arithmetic checked in Lean. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

variable {n : ℕ} {a b d : ℝ}

def Covered (n : ℕ) (b : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Normalized n f → (∀ t ∈ Icc (0:ℝ) n, |f t| ≤ 1) →
    ∀ x y : ℝ, x ∈ Icc (0:ℝ) 1 → x < y → y ≤ 1 →
      b ≤ harmonicSum n*(y-x) → |f y-f x| ≤ 12841/10000

theorem band (a d : ℝ) (hh : 9 ≤ harmonicSum n)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu : nearCost a b d ≤ 2841/10000) (hv : awayCost a b ≤ 2841/10000)
    (next : 1 ≤ d * decay (777/1000*b) ∨ Covered n d) : Covered n b := by
  intro f H h x y hx hxy hy hmin
  rcases le_total a (harmonicSum n*x) with hl|hl
  · exact (away_bound H hh h hx hxy hy ha hb hl hmin).trans (by linarith)
  have he := near_bound H hh h hx hy hxy hl ha' hb hmin hd
  rcases le_total (harmonicSum n*(y-x)) d with hr|hr
  · exact (he (Or.inl hr)).trans (by linarith)
  rcases next with h'|h'
  · exact (he (Or.inr h')).trans (by linarith)
  exact h' f H h x y hx hxy hy hr

theorem cover762 (hh : 9 ≤ harmonicSum n) : Covered n (762/1000) := by
  refine band (375/1000) (5000/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inl (by norm_num [decay]))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover685 (hh : 9 ≤ harmonicSum n) : Covered n (685/1000) := by
  refine band (402/1000) (762/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover762 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover634 (hh : 9 ≤ harmonicSum n) : Covered n (634/1000) := by
  refine band (420/1000) (685/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover685 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover597 (hh : 9 ≤ harmonicSum n) : Covered n (597/1000) := by
  refine band (433/1000) (634/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover634 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover568 (hh : 9 ≤ harmonicSum n) : Covered n (568/1000) := by
  refine band (443/1000) (597/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover597 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover544 (hh : 9 ≤ harmonicSum n) : Covered n (544/1000) := by
  refine band (451/1000) (568/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover568 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover524 (hh : 9 ≤ harmonicSum n) : Covered n (524/1000) := by
  refine band (458/1000) (544/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover544 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover505 (hh : 9 ≤ harmonicSum n) : Covered n (505/1000) := by
  refine band (464/1000) (524/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover524 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover487 (hh : 9 ≤ harmonicSum n) : Covered n (487/1000) := by
  refine band (469/1000) (505/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover505 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover470 (hh : 9 ≤ harmonicSum n) : Covered n (470/1000) := by
  refine band (475/1000) (487/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover487 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover452 (hh : 9 ≤ harmonicSum n) : Covered n (452/1000) := by
  refine band (480/1000) (470/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover470 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover434 (hh : 9 ≤ harmonicSum n) : Covered n (434/1000) := by
  refine band (486/1000) (452/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover452 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover415 (hh : 9 ≤ harmonicSum n) : Covered n (415/1000) := by
  refine band (492/1000) (434/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover434 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover393 (hh : 9 ≤ harmonicSum n) : Covered n (393/1000) := by
  refine band (498/1000) (415/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover415 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover368 (hh : 9 ≤ harmonicSum n) : Covered n (368/1000) := by
  refine band (506/1000) (393/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover393 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover337 (hh : 9 ≤ harmonicSum n) : Covered n (337/1000) := by
  refine band (515/1000) (368/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover368 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover297 (hh : 9 ≤ harmonicSum n) : Covered n (297/1000) := by
  refine band (526/1000) (337/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover337 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover241 (hh : 9 ≤ harmonicSum n) : Covered n (241/1000) := by
  refine band (541/1000) (297/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover297 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover154 (hh : 9 ≤ harmonicSum n) : Covered n (154/1000) := by
  refine band (564/1000) (241/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover241 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem cover0 (hh : 9 ≤ harmonicSum n) : Covered n (0/1000) := by
  refine band (601/1000) (154/1000) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (Or.inr (cover154 hh))
  · norm_num [nearCost,allowance,decayCost,envelope,decay,min_def,max_def]
  · norm_num [awayCost,allowance,decayCost,decay,max_def]

theorem firstCell_nine (hh : 9 ≤ harmonicSum n) : FirstCell n := by
  have hn := order_of_nine hh
  intro f H hu x hx y hy
  rw [radius, ite_eq_right (by omega : ¬ n < 25)]
  apply (le_abs_self _).trans
  have ht := cover0 hh f H hu
  have h0 : 0 ≤ harmonicSum n := by linarith
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm]
    have hb := ht x y hx h hy.2 (by rw [zero_div]; exact mul_nonneg h0 (sub_nonneg.mpr h.le))
    linarith only [hb]
  · rw [h];norm_num
  · have hb := ht y x hy h hx.2 (by rw [zero_div]; exact mul_nonneg h0 (sub_nonneg.mpr h.le))
    linarith only [hb]

theorem nine_upper (hh : 9 ≤ harmonicSum n) :
    W n ≤ ENNReal.ofReal (642124/1000000) :=
  upper_of_firstCell (by have := order_of_nine hh;omega) (firstCell_nine hh)

theorem nine_strict (hh : 9 ≤ harmonicSum n) : W n < W 3 :=
  compare (nine_upper hh)

end Whitney.Maximum
