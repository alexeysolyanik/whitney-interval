import WhitneyLean
import WhitneyWork.IntervalSheet

/-! A checked row propagates both bounds. At a knot a better value can
only come from one of the two enclosures for that same argument. -/
open Set Whitney.Kryakin
namespace Whitney.Maximum.Flow.Fixed

variable {n : ℕ} {u x c : ℚ} {a b : Knot} {I : List Input} {L : List Knot}

structure Known (n : ℕ) (b : Knot) : Prop where
  p : Site n b.x b.p
  r : RSite n b.x b.r
  t : tailAt n b.x b.t

theorem step (hn : 9 ≤ n) (he : Enclosures n I) (kb : Known n b)
    (loss : Loss n a.x b.x (fun i => (losses n a.x b.x i:ℝ)))
    (hs : stepCheck n I a b = true) : Known n a := by
  simp only [stepCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at hs
  obtain ⟨⟨⟨ha,hab,hb,hr,ht⟩,hr'⟩,hp'⟩ := hs
  have ha₀ : (0:ℝ)<a.x := by exact_mod_cast ha
  have ha₁ : (a.x:ℝ) ≤ 1 := by exact_mod_cast (hab.le.trans hb)
  have ra : RSite n a.x a.r := by
    rcases hr' with h|⟨q,hq,h₀,h₁⟩
    · exact Q.nodeR hn loss kb.r ⟨ha,hab,hb,h⟩
    · have h := (he q hq).2
      rw [h₀,h₁] at h
      exact TwoGrids.pointR (by omega) ha₀ ha₁ h
  refine ⟨?_,ra,Q.nodeT hn loss kb.r kb.t ⟨ha,hab,hb,hr,ht⟩⟩
  rcases hp' with (h|h)|⟨q,hq,h₀,h₁⟩
  · exact Q.nodeP hn loss kb.p ⟨ha,hab,hb,h⟩
  · rw [← h]
    exact site_of_remainder (by omega) ha₀ ha₁ ra
  · have h := (he q hq).1
    rw [h₀,h₁] at h
    exact TwoGrids.pointP (by omega) ha₀ ha₁ h

def Valid (n : ℕ) (L : List Knot) :=
  ∀ a ∈ L, 0 < a.x → tailAt n a.x a.t

theorem walk_sound (hn : 9 ≤ n) (he : Enclosures n I) (kb : Known n b)
    (hs : walk n I u b L = true) : leftCost n 0 b.x u ∧ Valid n L := by
  induction L generalizing b with
  | nil => simp [walk] at hs
  | cons a as ih =>
    rw [walk,Bool.and_eq_true] at hs
    have hl := hs.1
    simp only [leftCheck,Bool.and_eq_true,decide_eq_true_eq] at hl
    have hloss := Q.make_loss hl.1.2
    have hside := Q.left_ok hn hl.2 hl.1.1 hloss kb.p
    have hs' := hs.2
    cases as with
    | nil =>
      simp only [List.isEmpty_nil,ite_true,decide_eq_true_eq] at hs'
      rw [hs',Rat.cast_zero] at hside
      refine ⟨hside,?_⟩
      intro q hq hp
      rw [List.mem_singleton.mp hq,hs'] at hp
      exact False.elim (lt_irrefl _ hp)
    | cons d ds =>
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,Bool.and_eq_true] at hs'
      have ka := step hn he kb hloss hs'.1
      obtain ⟨hL,hV⟩ := ih ka hs'.2
      refine ⟨near_join hL hside,?_⟩
      intro q hq hp
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ka.t
      · exact hV q hq hp

theorem tail (h : Valid n L) (hs : contains L x c = true) : tailAt n x c := by
  simp only [contains,List.any_eq_true,decide_eq_true_eq] at hs
  obtain ⟨a,ha,rfl,rfl,hp⟩ := hs
  exact h a ha hp

end Whitney.Maximum.Flow.Fixed
