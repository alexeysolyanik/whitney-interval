import WhitneyLean
import WhitneyWork.MaximumSignal

/-! Best approximation and the sign of the first contact. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

variable {n : ℕ} {f : ℝ → ℝ} {a b T : ℝ}

theorem alt_map {A B C D : Set ℝ} {l : ℝ} (hac : A ⊆ C) (hbd : B ⊆ D)
    (h : Alt n A B l) : Alt n C D l := by
  induction n generalizing A B C D l with
  | zero => trivial
  | succ n ih =>
    obtain ⟨x,hx,hl,hr⟩ := h
    exact ⟨x,hac hx,hl,ih hbd hac hr⟩

def Excludes (n : ℕ) : Prop := ∀ f : ℝ → ℝ, Signal n f 1 →
  Alt (n+1) {x | x ∈ Icc (0:ℝ) 1 ∧ f x = 1} {x | x ∈ Icc (0:ℝ) 1 ∧ f x = -1} (-1) → False

theorem upper_of_excludes (hn : 0 < n) (H : Excludes n) : W n ≤ ENNReal.ofReal (500/779) := by
  apply whitneyConst_le
  intro f hf hw
  obtain ⟨P,hP,hE,hPa,hbest⟩ := exists_best_polynomial n hf
  let a := (bestApprox n f (Icc 0 1)).toReal
  let w := (modulus n f (Icc 0 1)).toReal
  let g := fun t => f t - P.eval t
  by_contra he
  have ha : 500/779*w < a := by
    have hh := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw)
      hE).mpr (lt_of_not_ge he)
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at hh
  have hp : 0 < a := lt_of_le_of_lt (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) ha
  have hsig (c : ℝ) (hc : |c| = 1) : Signal n (fun t => (c/a)*g t) 1 := by
    refine ⟨continuousOn_const.mul (hf.sub P.continuous.continuousOn),?_,?_⟩
    · intro t ht
      rw [abs_mul,abs_div,hc,abs_of_pos hp,one_div,inv_mul_le_iff₀ hp,mul_one]
      exact hPa t ht
    · intro x h hx
      have hd : |diff n h g x| ≤ w := by
        dsimp [g]
        rw [diff_sub_polynomial _ _ _ _ hP]
        exact (ENNReal.ofReal_le_iff_le_toReal hw).mp
          ((Real.eNorm_eq_ofReal_abs _).symm.le.trans (le_modulus hx))
      rw [diff_const_mul,abs_mul,abs_div,hc,abs_of_pos hp,one_div,inv_mul_le_iff₀ hp]
      linarith
  rcases alternation isCompact_Icc hn.ne' hf hP hp (l := -1)
    (fun _ hx => by linarith [hx.1]) hPa hbest with h | h
  · apply H _ (hsig 1 (by simp))
    refine alt_map ?_ ?_ h
    · rintro x ⟨hx,hx'⟩
      change g x = a at hx'
      exact ⟨hx,by rw [hx',div_mul_cancel₀ _ hp.ne']⟩
    · rintro x ⟨hx,hx'⟩
      change g x = -a at hx'
      exact ⟨hx,by rw [hx',mul_neg,div_mul_cancel₀ _ hp.ne']⟩
  · apply H _ (hsig (-1) (by norm_num))
    refine alt_map ?_ ?_ h
    · rintro x ⟨hx,hx'⟩
      change g x = -a at hx'
      exact ⟨hx,by rw [hx',mul_neg,div_mul_cancel₀ _ hp.ne',neg_neg]⟩
    · rintro x ⟨hx,hx'⟩
      change g x = a at hx'
      exact ⟨hx,by rw [hx',div_mul_cancel₀ _ hp.ne']⟩

def rel (a b t : ℝ) := (t-a)/(b-a)
def localize (f : ℝ → ℝ) (a b : ℝ) (t : ℝ) := f ((b-a)*t+a)

theorem localize_rel (hab : a < b) (f : ℝ → ℝ) (t : ℝ) :
    localize f a b (rel a b t) = f t := by
  rw [localize,rel,mul_div_cancel₀ _ (sub_pos.mpr hab).ne',sub_add_cancel]

theorem localize_first (f : ℝ → ℝ) (a b : ℝ) : localize f a b 0 = f a := by simp [localize]
theorem localize_next (f : ℝ → ℝ) (a b : ℝ) : localize f a b 1 = f b := by simp [localize]

theorem Signal.localize (H : Signal n f 1) (ha : 0 ≤ a) (hab : a < b) (ht : T ≤ 1) :
    Signal n (Maximum.localize f a b) (rel a b T) := by
  have hp := sub_pos.mpr hab
  have h := H.change (c := 1) (by simp) (b-a) a (rel a b T) (by
    intro x hx
    have he := (le_div_iff₀ hp).mp hx.2
    exact ⟨add_nonneg (mul_nonneg hp.le hx.1) ha,by linarith⟩)
  unfold Maximum.localize
  simpa only [one_mul] using h

theorem contact_strict {a b x y : ℝ} (h : x ≤ y) (hx : f x = a) (hy : f y = b)
    (he : a ≠ b) : x < y := lt_of_le_of_ne h (fun e => he (hx.symm.trans (e ▸ hy)))

end Whitney.Maximum
