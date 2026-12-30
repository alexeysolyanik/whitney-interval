import WhitneyLean
import WhitneyWork.Contacts
import WhitneyWork.MaximumSmooth

/-! A three-term calculation illustrating the recovery of a bound at a new site. -/
open Set
namespace Whitney.Successive
variable {g : ℝ → ℝ} {A p r x : ℝ}

/-- The two intermediate ordinates g(3x) and g(4x) cancel. -/
theorem three_steps (H : Contacts.Profile g A p r) (hx : 0 ≤ x) (h6 : 6*x ≤ 1) :
    18*A + 15*(A + g (2*x)) + (A - g (6*x)) ≤ 13 + 24*(A + g x) := by
  have up (s h : ℝ) (hs : 0 ≤ s) (hh : 0 ≤ h) (he : s + 3*h ≤ 1) :
      diff 3 h g s ≤ 1 := by
    refine (abs_le.mp (H.steps s h ?_)).2
    intro j hj
    exact ⟨by positivity, (add_le_add_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ) ≤ 3) hh) s).trans he⟩
  have a := up 0 x le_rfl hx (by linarith)
  have b := up x x hx hx (by linarith)
  have c := up 0 (2*x) le_rfl (by linarith) (by linarith)
  simp only [Maximum.diff_three, zero_add, H.zero, show x+x = 2*x by ring,
    show x+2*x = 3*x by ring, show x+3*x = 4*x by ring,
    show 2*(2*x) = 4*x by ring, show 3*(2*x) = 6*x by ring] at a b c
  linarith only [a,b,c]

theorem at_twice_first (H : Contacts.Profile g A p r) (hp : 6*p ≤ 1) :
    A + g (2*p) ≤ (13 - 18*A)/15 := by
  have hh := three_steps H H.left.le hp
  rw [H.first] at hh
  have hi := (abs_le.mp (H.bound (6*p) ⟨by linarith [H.left],hp⟩)).2
  linarith only [hh,hi]

end Whitney.Successive
