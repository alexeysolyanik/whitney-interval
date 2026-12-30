import WhitneyLean
import WhitneyWork.IntervalVertices

/-! The rounded estimate on one rectangle. All inequalities have the
same four prescribed values, so the positive and negative integer
coefficients can be compared before evaluating any of the arguments. -/
namespace Whitney.Successive.Sums.Rounded
open Atlas

noncomputable def target : ℝ := 64357 / 100000
def passes (a : Balance) : Bool :=
  decide (a.code = 0) && Nat.ble (a.bound+1) (2^80) &&
    decide ((a.cost : ℤ)*100000 + a.slope*64357 < 0)

theorem direct {v : ℕ → ℝ} {a : Balance} {A : ℝ}
    (h : Balance.valid v A a) (s : passes a = true) : A < target := by
  obtain ⟨x,hx,ex⟩ := h
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq] at s
  rw [s.1.1] at hx
  rw [hx.tight s.1.2] at ex
  have t : (a.cost:ℝ)*100000 + (a.slope:ℝ)*64357 < 0 := by
    exact_mod_cast s.2
  have hs : (a.slope:ℝ) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) a.cost]
  unfold target
  by_contra! hA
  linarith only [t,ex,mul_le_mul_of_nonpos_left hA hs.le]

def Enclosure (a b c d : ℕ) : Prop :=
  ∀ ⦃g : ℝ → ℝ⦄ ⦃A p r : ℝ⦄, Contacts.Profile g A p r →
    val a ≤ p → p ≤ val b → val c ≤ 1-r → 1-r ≤ val d → A < target

theorem verify {a b c d : ℕ} (w : List ℕ) (V₀ V₁ V₂ V₃ : Grid)
    (ok : passes (total w) = true)
    (h₁ : checkVertex w V₀ a c = true) (h₂ : checkVertex w V₁ b c = true)
    (h₃ : checkVertex w V₂ a d = true) (h₄ : checkVertex w V₃ b d = true) :
    Enclosure a b c d := by
  intro g A p r H ha hb hc hd
  obtain ⟨_,f⟩ := rectangle (vertex h₁) (vertex h₂) (vertex h₃) (vertex h₄) ha hb hc hd
  exact direct (valid_total H H.second f) ok

end Whitney.Successive.Sums.Rounded
