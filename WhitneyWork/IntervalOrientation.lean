import WhitneyLean
import WhitneyWork.IntervalVertices

/-! A choice of sign and direction from the trisection difference. -/
namespace Whitney.Successive.Sums
open Whitney.Maximum.Mesh
open Set

def Side (g : ℝ → ℝ) (A : ℝ) :=
  40*A - 120*g (1/3) + 19*g (1/2) ≤ 20

def sideRow : Balance :=
  ⟨40 * unit 0 - 120 * unit 4 + 19 * unit 5,179,20,0⟩

def thirdRow := 4*4096 + 6*4096^2 + 3*4096^3
def halfRow := 4 + 5*4096 + 6*4096^2 + 7*4096^3
def pad (ws : List ℕ) := thirdRow :: halfRow :: ws

variable {ws : List ℕ} {X : ℕ → ℝ} {g : ℝ → ℝ} {A p r : ℝ}

theorem choice (H : Contacts.Profile g A p r) :
    Side g A ∨ Side (fun t => -g (1-t)) A := by
  have t := (abs_le.mp (H.steps 0 (1/3) (by
    intro j hj
    interval_cases j <;> norm_num))).2
  rw [Maximum.diff_three,zero_add,zero_add,zero_add,show (3:ℝ)*(1/3)=1 by norm_num,
    H.zero,H.last] at t
  simp only [Side]
  rw [show (1:ℝ)-1/3=2*(1/3) by norm_num,show (1:ℝ)-1/2=1/2 by norm_num]
  by_contra! h
  linarith

theorem side_valid (H : Contacts.Profile g A p r) (S : Side g A)
    (F : Frame (pad ws) X p 0) : Balance.valid (g ∘ X) A sideRow := by
  have a : X 0 + X 6 = 2*X 4 ∧ X 4 + X 3 = 2*X 6 :=
    F.steps thirdRow (by simp [pad]) (by decide)
  have b : X 4 + X 6 = 2*X 5 ∧ X 5 + X 7 = 2*X 6 :=
    F.steps halfRow (by simp [pad]) (by decide)
  have e : X 4 = 1/3 := by linarith [F.start,F.last]
  have f : X 5 = 1/2 := by linarith [F.start,F.last]
  have s := (((Lift.unitVal (g ∘ X) (by decide : 0 < 4096)).nmul 40).sub
    ((Lift.unitVal (g ∘ X) (by decide : 4 < 4096)).nmul 120)).add
    ((Lift.unitVal (g ∘ X) (by decide : 5 < 4096)).nmul 19)
  norm_num [Function.comp,e,f,F.start,H.zero] at s
  refine ⟨_,s,?_⟩
  simpa [Side,sideRow] using S

def coarse (a : Balance) : Bool :=
  decide (a.code = 0) && Nat.ble (a.bound+1) (2^80) &&
    decide ((a.cost : ℤ)*1000000000 + a.slope*644999823 < 0)

def Arc (a b : ℕ) :=
  ∀ ⦃g : ℝ → ℝ⦄ ⦃A p r : ℝ⦄, Contacts.Profile g A p r → Side g A →
     Atlas.val a ≤ p → p ≤ Atlas.val b → A < 644999823/1000000000

theorem Arc.merge {a b c d : ℕ} (l : Arc a b) (h : Arc c d)
    (join : Atlas.cmp c b = true) : Arc a d := by
  intro g A p r H S ha hd
  rcases le_total p (Atlas.val b) with h' | h'
  · exact l H S ha h'
  · exact h H S ((Atlas.cmp_sound join).trans h') hd

theorem coarse_bound {a : Balance} {v : ℕ → ℝ}
    (h : Balance.valid v A a) (s : coarse a = true) : A < 644999823/1000000000 := by
  obtain ⟨x,hx,ex⟩ := h
  simp only [coarse,Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq] at s
  rw [s.1.1] at hx
  rw [hx.tight s.1.2] at ex
  have t : (a.cost:ℝ)*1000000000 + (a.slope:ℝ)*644999823 < 0 := by exact_mod_cast s.2
  have hs : (a.slope:ℝ) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) a.cost]
  by_contra! hA
  linarith only [t,ex,mul_le_mul_of_nonpos_left hA hs.le]

theorem arc_check {a b : ℕ} (w : List ℕ) (z : ℕ) (u v : Grid)
    (ok : coarse ((total (pad w)).add (sideRow.scale z)) = true)
    (ha : checkVertex (pad w) u a 0 = true)
    (hb : checkVertex (pad w) v b 0 = true) : Arc a b := by
  intro g A p r H S h₁ h₂
  obtain ⟨X,F⟩ := horizontal (vertex ha) (vertex hb) h₁ h₂
  rw [show Atlas.val 0 = 0 by norm_num [Atlas.val,Atlas.num,Atlas.den]] at F
  exact coarse_bound (Balance.plus (valid_total H H.zero F)
    (Balance.times (side_valid H S F) z)) ok

end Whitney.Successive.Sums

