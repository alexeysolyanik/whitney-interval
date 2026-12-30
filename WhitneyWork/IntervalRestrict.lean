import WhitneyLean
import WhitneyWork.IntervalBounds
import WhitneyWork.IntervalGrid

/-! Relate the lists of progression labels to the indexed rectangles. -/
namespace Whitney.Successive.Sums
open Whitney.Maximum Atlas

def twin (a b : ℕ) :=
  Nat.beq (Atlas.num a * den b + Atlas.num b * den a) (den a * den b)

theorem twin_spec {a b : ℕ} (h : twin a b = true) : val a + val b = 1 := by
  have ha : (den a:ℝ) ≠ 0 := by unfold den; positivity
  have hb : (den b:ℝ) ≠ 0 := by unfold den; positivity
  have ht : Atlas.num a * den b + Atlas.num b * den a = den a * den b := Nat.beq_eq.mp h
  unfold val
  rw [div_add_div _ _ ha hb, div_eq_iff (mul_ne_zero ha hb), one_mul]
  change ((Atlas.num a:ℝ) * den b + den a * Atlas.num b) = _
  rw [mul_comm (den a:ℝ) (Atlas.num b:ℝ)]
  exact_mod_cast ht

def sameBox (i a b c d : ℕ) := Nat.beq (atPos book i 0) a &&
    Nat.beq (atPos book i 1) b && twin (atPos book i 3) c && twin (atPos book i 2) d

def Sealed (i : ℕ) := ∀ ⦃g : ℝ → ℝ⦄ ⦃A p r : ℝ⦄, Contacts.Profile g A p r →
    inside book i p r → A < threshold

theorem seal_box {i a b c d : ℕ} (same : sameBox i a b c d = true)
    (test : Box a b c d) : Sealed i := by
  intro g A p r H hv
  obtain ⟨hl,hu,ha,hb⟩ := hv
  simp only [sameBox,Bool.and_eq_true,Nat.beq_eq] at same
  obtain ⟨⟨⟨rfl,rfl⟩,s⟩,t⟩ := same
  exact test H hl hu (by linarith only [twin_spec s,hb]) (by linarith only [twin_spec t,ha])

def tight (i : ℕ) := Atlas.cmp (atPos book i 1) 281474976710687 &&
    Atlas.cmp (atPos book i 3) 281474976710667

def Placed (i : ℕ) := Sealed i ∨ tight i = true
abbrev Batch := Lower.Data.Span Placed

theorem tight_range (i n : ℕ) (h : Table.all (fun j => tight (i+j)) n = true) :
    Batch i (i+n) := by
  intro k hk he
  right
  have hx := Table.all_spec h (i := k-i) (by omega)
  rwa [show i+(k-i) = k by omega] at hx

theorem single (i : ℕ) (h : Sealed i) : Batch i (i+1) := by
  intro k hk he
  have : k = i := by omega
  exact Or.inl (this.symm ▸ h)

theorem restrict (proofs : Batch 34 6454)
    {g : ℝ → ℝ} {A p r : ℝ} (H : Contacts.Profile g A p r)
    (hp : p ≤ r) (he : threshold ≤ A) :
    1/1821 < p ∧ p ≤ 1/32 ∧ p ≤ r ∧ r ≤ 1/12 := by
  obtain ⟨hl,_,i,li,ui,hit⟩ := remaining H hp he
  rcases proofs i li ui with h | h
  · exact False.elim ((h H hit).not_ge he)
  · rw [tight,Bool.and_eq_true] at h
    have e := hit.2.1.trans (cmp_sound h.1)
    have f := hit.2.2.2.trans (cmp_sound h.2)
    rw [show val 281474976710687 = 1/32 by norm_num [val,Atlas.num,den]] at e
    rw [show val 281474976710667 = 1/12 by norm_num [val,Atlas.num,den]] at f
    exact ⟨hl,e,hp,f⟩

end Whitney.Successive.Sums

