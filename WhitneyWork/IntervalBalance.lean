import WhitneyLean
import WhitneyWork.Contacts
import WhitneyWork.MaximumSmooth
import WhitneyWork.MaximumLift

/-! Integer checks for a sum of third differences.  Four reserved labels
refer to the four contacts.  Each other label is a point in the interval.
A negative weight on a difference is handled by reversing the progression. -/
namespace Whitney.Successive.Sums
open Whitney.Maximum.Mesh
open Set

def site (w j : ℕ) := (w >>> (12*j)) % 4096
def tag (w : ℕ) := (w >>> 48) % 4
def weight (w : ℕ) := w >>> 50
theorem small (w j : ℕ) : site w j < 4096 := Nat.mod_lt _ (by decide)

structure Balance where
  code : ℤ
  bound : ℕ
  cost : ℕ
  slope : ℤ

namespace Balance
def add (a b : Balance) : Balance :=
  ⟨a.code+b.code,a.bound+b.bound,a.cost+b.cost,a.slope+b.slope⟩
def scale (a : Balance) (n : ℕ) : Balance :=
  ⟨n*a.code,n*a.bound,n*a.cost,n*a.slope⟩
def zero : Balance := ⟨0,0,0,0⟩
def valid (v : ℕ → ℝ) (A : ℝ) (a : Balance) :=
  ∃ x : ℝ, Lift v a.code a.bound x ∧ x ≤ a.cost + a.slope*A
variable {v : ℕ → ℝ} {a b : Balance} {A : ℝ}

theorem plus (h : valid v A a) (g : valid v A b) : valid v A (a.add b) := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := g
  refine ⟨x+y,hx.add hy,?_⟩
  simp only [add, Nat.cast_add,Int.cast_add]
  linarith

theorem times (h : valid v A a) (n : ℕ) : valid v A (a.scale n) := by
  obtain ⟨x,hx,ex⟩ := h
  refine ⟨n*x,hx.nmul n,?_⟩
  simp only [scale,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  linarith only [mul_le_mul_of_nonneg_left ex (Nat.cast_nonneg (α := ℝ) n)]

def strict (a : Balance) : Bool :=
  decide (a.code = 0) && Nat.ble (a.bound+1) (2^80) &&
    decide ((a.cost : ℤ)*1000000000000000 + a.slope*643563680620671 < 0)

theorem excludes (h : valid v A a) (s : strict a = true) :
    A < 643563680620671/1000000000000000 := by
  obtain ⟨x,hx,ex⟩ := h
  simp only [strict,Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq] at s
  rw [s.1.1] at hx
  rw [hx.tight s.1.2] at ex
  have t : (a.cost:ℝ)*1000000000000000 + (a.slope:ℝ)*643563680620671 < 0 := by
    exact_mod_cast s.2
  have hs : (a.slope:ℝ) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) a.cost]
  by_contra! hA
  linarith only [t,ex,mul_le_mul_of_nonpos_left hA hs.le]
end Balance

def row (w : ℕ) : Balance :=
  let i := site w 0
  if tag w = 0 then
    ⟨unit i - 3 * unit (site w 1) + 3 * unit (site w 2) - unit (site w 3),8,1,0⟩
  else if tag w = 1 then ⟨unit i,1,0, if i=1 ∨ i=3 then -1 else 1⟩
  else ⟨-unit i,1,0, if i=0 ∨ i=2 then -1 else 1⟩

def total : List ℕ → Balance
 | [] => .zero
 | w :: tail => ((row w).scale (weight w)).add (total tail)

def chain (X : ℕ → ℝ) (w : ℕ) :=
  X (site w 0)+X (site w 2) = 2*X (site w 1) ∧
  X (site w 1)+X (site w 3) = 2*X (site w 2)

structure Frame (ws : List ℕ) (X : ℕ → ℝ) (p q : ℝ) : Prop where
  start : X 0 = 0
  first : X 1 = p
  second : X 2 = q
  last : X 3 = 1
  mem : ∀ i, X i ∈ Icc (0:ℝ) 1
  steps : ∀ w ∈ ws, tag w = 0 → chain X w

variable {ws : List ℕ} {X : ℕ → ℝ} {g : ℝ → ℝ} {A p q r : ℝ}

theorem valid_diff (H : Contacts.Profile g A p r)
    (F : Frame ws X p q) {w : ℕ} (hw : w ∈ ws) (ht : tag w = 0) :
    Balance.valid (g ∘ X) A (row w) := by
  obtain ⟨h₁,h₂⟩ := F.steps w hw ht
  let a := X (site w 0)
  let d := X (site w 1) - a
  have y₁ : a+d = X (site w 1) := by unfold d; ring
  have y₂ : a+2*d = X (site w 2) := by unfold d a; linarith
  have y₃ : a+3*d = X (site w 3) := by unfold d a; linarith
  have h := (abs_le.mp (H.steps a d (by
    intro j hj
    interval_cases j
    · simpa [a] using F.mem (site w 0)
    · simpa only [Nat.cast_one,one_mul,y₁] using F.mem (site w 1)
    · simpa only [Nat.cast_ofNat,y₂] using F.mem (site w 2)
    · simpa only [Nat.cast_ofNat,y₃] using F.mem (site w 3)))).2
  rw [Maximum.diff_three,y₁,y₂,y₃] at h
  let e (i : ℕ) := Lift.unitVal (g ∘ X) (small w i)
  have he := (((e 0).sub ((e 1).nmul 3)).add ((e 2).nmul 3)).sub (e 3)
  norm_num [Function.comp] at he
  simp only [row,ht,↓reduceIte]
  refine ⟨_,he,?_⟩
  simpa [a] using h

theorem valid_row (H : Contacts.Profile g A p r) (hq : g q = A)
    (F : Frame ws X p q) {w : ℕ} (hw : w ∈ ws) :
    Balance.valid (g ∘ X) A (row w) := by
  by_cases ht : tag w = 0
  · exact valid_diff H F hw ht
  simp only [row,ht,↓reduceIte]
  let i := site w 0
  have h := abs_le.mp (H.bound (X i) (F.mem i))
  have e := Lift.unitVal (g ∘ X) (small w 0)
  split
  · refine ⟨_,e,?_⟩
    change g (X i) ≤ (↑(0:ℕ) : ℝ) + (↑(if i=1 ∨ i=3 then (-1:ℤ) else 1):ℝ)*A
    split
    · next q => rcases q with q | q <;> simp [q,F.first,F.last,H.first,H.last]
    · simpa using h.2
  · refine ⟨_,e.neg,?_⟩
    change -g (X i) ≤ (↑(0:ℕ) : ℝ) + (↑(if i=0 ∨ i=2 then (-1:ℤ) else 1):ℝ)*A
    split
    · next q => rcases q with q | q <;> simp [q,F.start,F.second,H.zero,hq]
    · push_cast
      linarith [h.1]

theorem valid_total (H : Contacts.Profile g A p r) (hq : g q = A)
    (F : Frame ws X p q) : Balance.valid (g ∘ X) A (total ws) := by
  suffices ∀ t : List ℕ, t ⊆ ws → Balance.valid (g ∘ X) A (total t) from this ws (by rfl)
  intro t
  induction t with
  | nil => exact fun _ => ⟨0,Lift.zero _,by simp [total,Balance.zero]⟩
  | cons w t ih =>
    intro h
    exact Balance.plus (Balance.times (valid_row H hq F (w := w) (h (by simp))) (weight w))
      (ih (fun _ hx => h (List.mem_cons_of_mem _ hx)))

theorem exclude (H : Contacts.Profile g A p r)
    (F : Frame ws X p (1-r)) (ok : (total ws).strict = true) :
    A < 643563680620671/1000000000000000 :=
  Balance.excludes (valid_total H H.second F) ok

def readWords : ℕ → ℕ → List ℕ → List ℕ
 | 0,_,t => t
 | k+1,z,t => z % 79228162514264337593543950336 :: readWords k (z >>> 96) t
end Whitney.Successive.Sums

