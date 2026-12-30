import WhitneyLean
import WhitneyWork.SendovCheck
import WhitneyWork.KryakinPackingProof

/-!
A label stands for one real function value. A natural number stores the
coefficients of a positive linear combination of these values. The total
cost bounds every digit. This lets us use the digit lemma from the proof
of Kryakin's conjecture even when different labels have equal values.
-/

open Finset
namespace Whitney.Sendov

def Represents (V : ℕ → ℝ) (N B : ℕ) (y : ℝ) : Prop :=
  ∃ c : ℕ → ℕ, (∀ i, c i ≤ B) ∧
    N = ∑ i ∈ range 4096, c i * (2^80)^i ∧
    y = ∑ i ∈ range 4096, (c i : ℝ) * V i

variable {V : ℕ → ℝ} {M N A B : ℕ} {x y : ℝ}

theorem Represents.zero (V : ℕ → ℝ) (B : ℕ) : Represents V 0 B 0 :=
  ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp, by simp⟩

theorem Represents.single (V : ℕ → ℝ) {i : ℕ} (hi : i < 4096) (w : ℕ) :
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
    (ha : A < 2^80) (hb : B < 2^80) (he : M = N) : x = y := by
  obtain ⟨c, hc, hM, hx⟩ := h
  obtain ⟨d, hd, hN, hy⟩ := h'
  rw [hx, hy]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 4095 := Nat.le_of_lt_succ (mem_range.mp hi)
  have ex := Kryakin.digit_sum (d := 4095) (show 0 < (2:ℕ)^80 by decide) c
    (fun j _ => (hc j).trans_lt ha) i hi'
  have ey := Kryakin.digit_sum (d := 4095) (show 0 < (2:ℕ)^80 by decide) d
    (fun j _ => (hd j).trans_lt hb) i hi'
  have e : c i = d i := by
    refine ex.symm.trans (Eq.trans ?_ ey)
    exact congrArg (fun z => Kryakin.digitAt (2^80) z i) (hM.symm.trans (he.trans hN))
  rw [e]

/-- Both sides of a signed sum of rows, together with the price paid
in third differences and residual values. -/
def Paid (V : ℕ → ℝ) (w M : ℝ) (pos neg size cost residue : ℕ) : Prop :=
  ∃ a b : ℝ, Represents V pos (4*size) a ∧ Represents V neg (4*size) b ∧
    |a-b| ≤ (cost : ℝ)*w + (residue : ℝ)*M

theorem Paid.add {w M : ℝ} {p q r s k l i j a b : ℕ} (h : Paid V w M p q k i a)
    (h' : Paid V w M r s l j b) : Paid V w M (p+r) (q+s) (k+l) (i+j) (a+b) := by
  obtain ⟨x,y,hx,hy,hc⟩ := h
  obtain ⟨x',y',hx',hy',hc'⟩ := h'
  rw [Paid,mul_add]
  refine ⟨x+x',y+y',hx.add hx',hy.add hy',?_⟩
  rw [show x+x'-(y+y') = (x-y)+(x'-y') by ring, Nat.cast_add,Nat.cast_add]
  exact (abs_add_le _ _).trans (by linarith)

theorem Paid.cancel {w M : ℝ} {p q k a b S : ℕ}
    (h : Paid V w M p q k a b) (he : p = q + lane 3 S)
    (hc : 4*k+S+1 ≤ 2^80) :
    (S:ℝ)*|V 3| ≤ (a:ℝ)*w + (b:ℝ)*M := by
  obtain ⟨x,y,hx,hy,h⟩ := h
  have P := Represents.single V (i := 3) (by decide) S
  have E := hx.unique (hy.add P) (by omega) (by omega) he
  rw [E,add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg S)] at h
  exact h

end Whitney.Sendov
