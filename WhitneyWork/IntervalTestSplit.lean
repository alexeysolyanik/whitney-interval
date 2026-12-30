import WhitneyLean
import WhitneyWork.IntervalFinite

namespace Whitney.Maximum.Flow.Fixed
variable {n : ℕ} {a b : Knot} {l u : ℚ} {I : List Input} {L : List Knot}
    {s : Sheet} {d : Strip} {D : List Strip}

theorem walk_cons (h : (leftCheck n u a b && stepCheck n I a b) = true)
    (hx : walk n I u a L = true) : walk n I u b (a::L) = true := by
  cases L with
  | nil => simp [walk] at hx
  | cons =>
    rw [walk]
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,Bool.and_eq_true]
    exact ⟨(Bool.and_eq_true _ _ |>.mp h).1,(Bool.and_eq_true _ _ |>.mp h).2,hx⟩

theorem cover_cons (h : stripCheck n s l d = true)
    (hx : cover n s d.d D = true) : cover n s l (d::D) = true := by
  cases D with
  | nil => simp [cover] at hx
  | cons =>
    rw [cover]
    exact Bool.and_eq_true _ _ |>.mpr ⟨h,hx⟩

def other (n : ℕ) (s : Sheet) :=
  decide (Q.alpha n 1 / (n:ℚ) ≤ s.start) &&
    contains s.knots s.u s.atU && contains s.knots s.v s.atV &&
    decide (0 < s.v ∧ s.v ≤ 1/2 ∧ s.v*Q.qPole n s.v ≤ 1 ∧
      2*Q.prod (Kryakin.mainIndices n) s.v+2*s.atV ≤ 12776/10000)

theorem test_split (h : other n s = true)
    (hw : walk n s.inputs s.u ⟨1,s.start,s.start,s.start⟩ s.knots = true)
    (hc : cover n s 0 s.strips = true) : test n s = true := by
  simp only [other,Bool.and_eq_true] at h
  simp only [test,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨h.1.1.1,hw⟩,h.1.1.2⟩,h.1.2⟩,hc⟩,h.2⟩

end Whitney.Maximum.Flow.Fixed
