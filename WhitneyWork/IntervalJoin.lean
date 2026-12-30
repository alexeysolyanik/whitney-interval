import WhitneyLean
import WhitneyWork.IntervalCube

/-! The integer tests for eight vertices of an auxiliary box,
four vertices of a final rectangle, and one chain of overlapping
closed intervals. -/
namespace Whitney.Successive.Sums.Rounded
open Atlas Set
noncomputable section
variable {ws cs : List ℕ} {a b c d t u β : ℕ}

theorem Gains.cons {w : ℕ} (a : Fact (key w)) (h : Gains cs) :
    Gains (w :: cs) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | k
  · exact a
  exact h i k

theorem Gains.empty : Gains [] := by intro i hi; simp at hi

def slice (ws cs : List ℕ) (a b c d y : ℕ) :=
  ∀ ⦃p q : ℝ⦄, p ∈ Icc (val a) (val b) → q ∈ Icc (val c) (val d) →
     PlacedAt ws cs p q (val y)

theorem face {y : ℕ} (V₀ V₁ V₂ V₃ : Grid)
    (h₁ : ready ws cs V₀ a c y = true) (h₂ : ready ws cs V₁ b c y = true)
    (h₃ : ready ws cs V₂ a d y = true) (h₄ : ready ws cs V₃ b d y = true) :
    slice ws cs a b c d y := by
  intro p q hp hq
  exact atFour (ready_ok h₁) (ready_ok h₂) (ready_ok h₃) (ready_ok h₄) hp hq

theorem establish (ws cs : List ℕ) (β : ℕ) (showing : Gains cs)
    (ok : enough (joint (total ws) cs) β (height t) (fee cs) = true)
    (l : slice ws cs (coord t 0) (coord t 1) (coord t 2) (coord t 3) (coord t 4))
    (h : slice ws cs (coord t 0) (coord t 1) (coord t 2) (coord t 3) (coord t 5)) :
    Fact t := by
  intro f A p r y H ht hyp
  obtain ⟨hl,hr,hy⟩ := hyp
  obtain ⟨X,F,E,used⟩ := atEnds (l hl hr) (h hl hr) hy
  obtain ⟨z,hz,cost⟩ := whole H ht F showing used
  have he := (conclude ht hz cost ok).1
  simpa only [Function.comp_apply,E] using he.le

theorem close (ws cs : List ℕ) (showing : Gains cs)
    (ok : enough (joint (total ws) cs) 0 0 (fee cs) = true)
    (l : slice ws cs a b c d 0) : Enclosure a b c d := by
  intro f A p r H hp hu hr hv
  by_contra! h
  obtain ⟨X,F,_,used⟩ := l ⟨hp,hu⟩ ⟨hr,hv⟩
  obtain ⟨z,hz,cost⟩ := whole H h F showing used
  exact (lt_irrefl 0) (conclude h hz cost ok).2

def subcheck (b a : ℕ) :=
  cmp (coord a 0) (coord b 0) && cmp (coord b 1) (coord a 1) &&
  cmp (coord a 2) (coord b 2) && cmp (coord b 3) (coord a 3) &&
  Nat.ble (height b) (height a)

def path (b : ℕ) : ℕ → List ℕ → Bool
  | start, [] => cmp (coord b 5) start
  | start, i :: tail =>
    subcheck b i && cmp (coord i 4) start && path b (coord i 5) tail

def proved (l : List ℕ) := ∀ i ∈ l, Fact i
theorem proved.cons (a : Fact t) (b : proved cs) : proved (t :: cs) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | k
  · exact a
  exact b i k
theorem proved.empty : proved [] := by intro i hi; simp at hi

theorem join_aux (l : List ℕ) (cert : proved l) (test : path b t l = true)
    {f : ℝ → ℝ} {A p r y : ℝ} (H : Contacts.Profile f A p r) (ht : target ≤ A)
    (left : rangeAt b 0 p) (right : rangeAt b 2 (1-r))
    (lo : val t < y) (hi : y ≤ val (coord b 5)) :
    (height b:ℝ) ≤ scale*(A+f y) := by
  induction l generalizing t with
  | nil => exact False.elim (lo.not_ge (hi.trans (cmp_sound test)))
  | cons i l ih =>
    simp only [path,subcheck,Bool.and_eq_true,Nat.ble_eq] at test
    obtain ⟨⟨⟨⟨⟨⟨s₁,s₂⟩,s₃⟩,s₄⟩,hs⟩,h₁⟩,h₂⟩ := test
    rcases le_or_gt y (val (coord i 5)) with h|h
    · have hp : rangeAt i 0 p := ⟨(cmp_sound s₁).trans left.1,left.2.trans (cmp_sound s₂)⟩
      have hr : rangeAt i 2 (1-r) := ⟨(cmp_sound s₃).trans right.1,right.2.trans (cmp_sound s₄)⟩
      have hy : rangeAt i 4 y := ⟨(cmp_sound h₁).trans lo.le,h⟩
      exact (Nat.cast_le.mpr hs).trans (cert i (by simp) H ht ⟨hp,hr,hy⟩)
    · exact ih (fun j hj => cert j (List.mem_cons_of_mem _ hj)) h₂ h

theorem join (l : List ℕ) (cert : proved l)
    (test : subcheck b a && cmp (coord a 4) (coord b 4) && path b (coord a 5) l = true)
    (first : Fact a) : Fact b := by
  intro f A p r y H ht hyp
  obtain ⟨left,right,lo,hi⟩ := hyp
  simp only [subcheck,Bool.and_eq_true,Nat.ble_eq] at test
  obtain ⟨⟨⟨⟨⟨⟨s₁,s₂⟩,s₃⟩,s₄⟩,hs⟩,h₁⟩,h₂⟩ := test
  rcases le_or_gt y (val (coord a 5)) with h|h
  · have hp : rangeAt a 0 p := ⟨(cmp_sound s₁).trans left.1,left.2.trans (cmp_sound s₂)⟩
    have hr : rangeAt a 2 (1-r) := ⟨(cmp_sound s₃).trans right.1,right.2.trans (cmp_sound s₄)⟩
    have hy : rangeAt a 4 y := ⟨(cmp_sound h₁).trans lo,h⟩
    exact (Nat.cast_le.mpr hs).trans (first H ht ⟨hp,hr,hy⟩)
  · exact join_aux l cert h₂ H ht left right h hi

end
end Whitney.Successive.Sums.Rounded
