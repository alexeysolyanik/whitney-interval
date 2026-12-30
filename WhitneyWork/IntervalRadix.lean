import WhitneyLean
import WhitneyWork.IntervalRows
import WhitneyWork.KryakinPackingProof

/-!
Extension of SendovPacking and MaximumLift to base 2^128.
A label stands for one real number, either a point value or a primitive. A natural number stores the
coefficients of a positive linear combination of these values. The total
cost bounds every digit. This lets us use the digit lemma from the proof
of Kryakin's conjecture even when different labels have equal values.
-/

open Finset
namespace Whitney.Maximum.Flow.Node

def lane (i w : ℕ) := w <<< (128*i)
def unit (i : ℕ) : ℤ := ((1:ℕ) <<< (128*i) : ℕ)
def isum (p : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => isum p k + p k


def Represents (V : ℕ → ℝ) (N B : ℕ) (y : ℝ) : Prop :=
  ∃ c : ℕ → ℕ, (∀ i, c i ≤ B) ∧
    N = ∑ i ∈ range 1024, c i * (2^128)^i ∧
    y = ∑ i ∈ range 1024, (c i : ℝ) * V i

variable {V : ℕ → ℝ} {M N A B : ℕ} {x y : ℝ}

theorem Represents.zero (V : ℕ → ℝ) (B : ℕ) : Represents V 0 B 0 :=
  ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp, by simp⟩

theorem Represents.single (V : ℕ → ℝ) {i : ℕ} (hi : i < 1024) (w : ℕ) :
    Represents V (lane i w) w (w * V i) := by
  refine ⟨fun j => if i = j then w else 0, fun j => by dsimp only; split <;> omega, ?_, ?_⟩
  · simp [lane, Nat.shiftLeft_eq, pow_mul, ite_mul, hi]
  · simp [ite_mul, hi]

theorem Represents.add (h : Represents V M A x) (h' : Represents V N B y) :
    Represents V (M+N) (A+B) (x+y) := by
  obtain ⟨c, hc, hM, hx⟩ := h
  obtain ⟨d, hd, hN, hy⟩ := h'
  refine ⟨fun i => c i + d i, fun i => Nat.add_le_add (hc i) (hd i), ?_, ?_⟩
  · simp only [hM,hN,add_mul,sum_add_distrib]
  · simp only [hx,hy,Nat.cast_add,add_mul,sum_add_distrib]

theorem Represents.mono (h : Represents V M A x) (h' : A ≤ B) :
    Represents V M B x := by
  obtain ⟨c, hc, hM, hx⟩ := h
  exact ⟨c, fun i => (hc i).trans h', hM, hx⟩

theorem Represents.unique (h : Represents V M A x) (h' : Represents V N B y)
    (ha : A < 2^128) (hb : B < 2^128) (he : M = N) : x = y := by
  obtain ⟨c, hc, hM, hx⟩ := h
  obtain ⟨d, hd, hN, hy⟩ := h'
  rw [hx, hy]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 1023 := Nat.le_of_lt_succ (mem_range.mp hi)
  have ex := Kryakin.digit_sum (d := 1023) (show 0 < (2:ℕ)^128 by decide) c
    (fun j _ => (hc j).trans_lt ha) i hi'
  have ey := Kryakin.digit_sum (d := 1023) (show 0 < (2:ℕ)^128 by decide) d
    (fun j _ => (hd j).trans_lt hb) i hi'
  have e : c i = d i := by
    refine ex.symm.trans (Eq.trans ?_ ey)
    exact congrArg (fun z => Kryakin.digitAt (2^128) z i) (hM.symm.trans (he.trans hN))
  rw [e]

end Whitney.Maximum.Flow.Node

namespace Whitney.Maximum.Flow.Node
/-- Two unsigned packed vectors represent a signed identity. -/
def Lift (V : ℕ → ℝ) (s : ℤ) (b : ℕ) (u : ℝ) : Prop :=
  ∃ p q : ℕ, ∃ x y : ℝ, Represents V p b x ∧ Represents V q b y ∧
    s = (p:ℤ)-q ∧ u = x-y

variable {V : ℕ → ℝ} {a b : ℕ} {u v : ℝ} {p q : ℤ}

theorem Lift.tight (h : Lift V 0 b u) (hb : b < 2^128) : u = 0 := by
  obtain ⟨i,j,x,y,hx,hy,e,rfl⟩ := h
  exact sub_eq_zero.mpr (hx.unique hy hb hb (by omega))

theorem Lift.incB (h : Lift V p a u) (hb : a ≤ b) : Lift V p b u := by
  obtain ⟨i,j,x,y,hx,hy,e,f⟩ := h
  exact ⟨i,j,x,y,hx.mono hb,hy.mono hb,e,f⟩

theorem Lift.add (h : Lift V p a u) (g : Lift V q b v) :
    Lift V (p+q) (a+b) (u+v) := by
  obtain ⟨i,j,x,y,hx,hy,rfl,rfl⟩ := h
  obtain ⟨k,l,s,t,hs,ht,rfl,rfl⟩ := g
  exact ⟨_,_,_,_,hx.add hs,hy.add ht,by omega,by ring⟩

theorem Lift.neg (h : Lift V p a u) : Lift V (-p) a (-u) := by
  obtain ⟨i,j,x,y,hx,hy,rfl,rfl⟩ := h
  exact ⟨_,_,_,_,hy,hx,by omega,by ring⟩

theorem Lift.sub (h : Lift V p a u) (g : Lift V q b v) :
    Lift V (p-q) (a+b) (u-v) := by simpa only [sub_eq_add_neg] using h.add g.neg

theorem rep_mul {x : ℝ} (h : Represents V a b x) (t : ℕ) :
    Represents V (t*a) (t*b) (t*x) := by
  obtain ⟨c,hc,he,hf⟩ := h
  exact ⟨fun i => t*c i,fun i => Nat.mul_le_mul_left _ (hc i),
    by rw [he];simp only [mul_sum,mul_assoc],by rw [hf];simp only [mul_sum,Nat.cast_mul,mul_assoc]⟩

theorem Lift.nmul (h : Lift V p a u) (t : ℕ) :
    Lift V ((t:ℤ)*p) (t*a) ((t:ℝ)*u) := by
  obtain ⟨i,j,x,y,hx,hy,rfl,rfl⟩ := h
  exact ⟨_,_,_,_,rep_mul hx t,rep_mul hy t,by push_cast;ring,by ring⟩

theorem Lift.imul (h : Lift V p a u) (t : ℤ) :
    Lift V (t*p) (t.natAbs*a) ((t:ℝ)*u) := by
  cases t with
  | ofNat t => exact h.nmul t
  | negSucc t =>
    rw [show Int.negSucc t = -((t+1:ℕ):ℤ) by omega,Int.natAbs_neg,
      Int.natAbs_natCast,neg_mul,Int.cast_neg,Int.cast_natCast,neg_mul]
    exact (h.nmul (t+1)).neg

theorem Lift.unitVal (V : ℕ → ℝ) {i : ℕ} (hi : i < 1024) :
    Lift V (unit i) 1 (V i) := by
  exact ⟨_,_,_,_,Represents.single V hi 1,Represents.zero V 1,by simp [unit,lane],by simp⟩

theorem Lift.zero (V : ℕ → ℝ) : Lift V 0 0 0 :=
  ⟨_,_,_,_,Represents.zero V 0,Represents.zero V 0,by simp,by simp⟩

theorem Lift.sum {P : ℕ → ℤ} {X : ℕ → ℝ} {k b : ℕ}
    (h : ∀ i, i < k → Lift V (P i) b (X i)) :
    Lift V (isum P k) (k*b) (∑ i ∈ range k, X i) := by
  induction k with
  | zero => simpa [isum] using Lift.zero V
  | succ k ih =>
    rw [isum,Nat.succ_mul,sum_range_succ]
    exact (ih (fun _ hi => h _ (by omega))).add (h _ (by omega))

end Whitney.Maximum.Flow.Node
