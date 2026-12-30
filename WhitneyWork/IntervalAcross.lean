import WhitneyLean
import WhitneyWork.IntervalWalk

/-! Reduction to two explicit numerical comparisons. -/
open Set Whitney.Kryakin
namespace Whitney.Maximum.Flow.Fixed

variable {n : ℕ} {l : ℚ} {s : Sheet} {D : List Strip}

theorem cover_sound (hn : 9 ≤ n) (hv : Valid n s.knots) (hl : leftCost n 0 1 s.u)
    (hu : tailAt n s.u s.atU) (hs : cover n s l D = true) : Rows n s.v l 1 := by
  induction D generalizing l with
  | nil => simp [cover] at hs
  | cons d ds ih =>
    rw [cover,Bool.and_eq_true] at hs
    have hg := hs.1
    simp only [stripCheck,Bool.and_eq_true,decide_eq_true_eq] at hg
    obtain ⟨⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,h₉⟩,hcost⟩ := hg
    have hsub : Icc (l:ℝ) d.d ⊆ Icc (0:ℝ) 1 :=
      Icc_subset_Icc (by exact_mod_cast h₁) (by exact_mod_cast h₃)
    have hL : leftCost n l d.d s.u := fun x hx => hl x (hsub hx)
    have hband := Q.band (v:=s.v) hn d.k hL hu (tail hv h₉) ⟨h₁,h₂,h₄,h₅,h₆,h₇,h₈⟩ hcost
    have hs' := hs.2
    cases ds with
    | nil =>
      simp only [List.isEmpty_nil,ite_true,decide_eq_true_eq] at hs'
      rwa [hs',Rat.cast_one] at hband
    | cons e es =>
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false] at hs'
      exact rows_join hband (ih hs')

theorem verified (hn : 9 ≤ n) (he : Enclosures n s.inputs) (h : test n s = true) :
    FirstCell n := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hi,hw⟩,hu⟩,hv⟩,hc⟩,hf⟩ := h
  have H := Q.init hn hi
  obtain ⟨hl,ht⟩ := walk_sound (b:=⟨1,s.start,s.start,s.start⟩) (u:=s.u) (L:=s.knots) hn he ⟨H.2.1,H.1,H.2.2⟩ hw
  change leftCost n 0 ((1:ℚ):ℝ) s.u at hl
  rw [Rat.cast_one] at hl
  apply Q.finish (v:=s.v) (c:=s.atV) hn (tail ht hv) _ hf
  rw [Rat.cast_one]
  exact cover_sound (s:=s) (D:=s.strips) hn ht hl (tail ht hu) hc

end Whitney.Maximum.Flow.Fixed
