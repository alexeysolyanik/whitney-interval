import WhitneyLean
import WhitneyWork.IntervalLocal
import WhitneyWork.IntervalDirect

/-! Transfer from the 6,420 numbered rectangles to the best error.
The cover, the short interval and the 33 triangles are already proved. -/
namespace Whitney.Successive.Sums.Rounded
open Atlas Whitney.Maximum

def ClosedBox (i : ℕ) := ∀ ⦃g : ℝ → ℝ⦄ ⦃A p r : ℝ⦄, Contacts.Profile g A p r →
    inside book i p r → A < target
abbrev Range := Lower.Data.Span ClosedBox

theorem finish {i a b c d : ℕ} (same : sameBox i a b c d = true)
    (test : Enclosure a b c d) : ClosedBox i := by
  intro g A p r H hv
  obtain ⟨hl,hu,ha,hb⟩ := hv
  simp only [sameBox,Bool.and_eq_true,Nat.beq_eq] at same
  obtain ⟨⟨⟨rfl,rfl⟩,s⟩,t⟩ := same
  exact test H hl hu (by linarith only [twin_spec s,hb]) (by linarith only [twin_spec t,ha])

theorem outer {i : ℕ} (h : Sealed i) : ClosedBox i := by
  intro g A p r H hv
  exact (h H hv).trans (by norm_num [threshold,target])

theorem bound (done : Range 34 6454) {g : ℝ → ℝ} {A p r : ℝ}
    (H : Contacts.Profile g A p r) (hp : p ≤ r) : A < target := by
  rcases lt_or_ge A threshold with ha|ha
  · exact ha.trans (by norm_num [threshold,target])
  obtain ⟨_,_,i,lo,hi,h⟩ := remaining H hp ha
  exact done i lo hi H h

theorem inner (done : Range 34 6454) : Inner := by
  intro g A p r H _ _ hp _
  exact (bound done H hp).le

theorem third (done : Range 34 6454) :
    ENNReal.ofReal (6425601/10000000) ≤ W 3 ∧ W 3 ≤ ENNReal.ofReal (64357 / 100000) := by
  refine ⟨?_,upper_of_inner (inner done)⟩
  rw [show (6425601:ℝ)/10000000=12851202000/20000000000 by norm_num]
  exact Lower.sample_bound

end Whitney.Successive.Sums.Rounded
