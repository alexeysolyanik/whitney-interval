import WhitneyLean
import WhitneyWork.IntervalWholeVariation

/-! Remove one factor by exact division. All products with one omitted
factor on the same interval now use a common digit width. -/
namespace Whitney.Maximum.Flow.Q.RowsInt
open Whitney.Kryakin Shift Digits
namespace Trim
variable {d a b j bits : ℕ} {l : List ℕ} {x y : ℚ}

theorem divide (d a b X : ℕ) (hj : j ∈ l) :
    Digits.packedProd d a b X l = ((d*j-a)+(d*j-b)*X)*Digits.packedProd d a b X (l.erase j) := by
  induction l with
  | nil => simp at hj
  | cons r rs ih =>
    by_cases h : r = j
    · subst r; simp [Digits.packedProd]
    rw [List.erase_cons_tail (by simpa using h)]
    rw [Digits.packedProd, ih (by simpa [Ne.symm h] using hj), Digits.packedProd]
    ring

theorem same (h : admissible d a b bits x y l = true)
    (hj : j ∈ l) (hu : 0 < (d*j-a)+(d*j-b)) :
    admissible d a b bits x y (l.erase j) = true := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h ⊢
  obtain ⟨⟨hd,hx,hy,hv⟩,hp⟩ := h
  rw [divide _ _ _ _ hj, mul_one] at hv
  exact ⟨⟨hd,hx,hy,lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hu) hv⟩,
    fun i hi => hp _ (List.mem_of_mem_erase hi)⟩

def exactRow (d a b bits j : ℕ) (l : List ℕ) (h : 0 < Digits.scaleProd d (l.erase j)) : Row :=
  let X := 2^bits
  let v := Digits.packedProd d a b X l / ((d*j-a)+(d*j-b)*X)
  ⟨Digits.scaleProd d (l.erase j),fun i => ↑((v >>> (bits*(min i (l.erase j).length))) % X),h⟩

theorem exactRow_eq (hp : 0 < Digits.scaleProd d (l.erase j)) (hj : j ∈ l)
    (ht : 0 < (d*j-a)+(d*j-b)*2^bits) :
    exactRow d a b bits j l hp = packed d a b bits (l.erase j) hp := by
  unfold exactRow packed
  dsimp only
  rw [divide _ _ _ _ hj,Nat.mul_div_cancel_left _ ht]

def skipOne (x y : ℚ) (l : List ℕ) (j : ℕ) : Row :=
  let d := x.den.lcm y.den
  let a := x.num.toNat*(d/x.den)
  let b := y.num.toNat*(d/y.den)
  let bits := (Digits.packedProd d a b 1 l).log2+1
  if h : admissible d a b bits x y l = true ∧ j ∈ l ∧
      0 < (d*j-a)+(d*j-b) ∧ 0 < (d*j-a)+(d*j-b)*2^bits ∧ 0 < Digits.scaleProd d (l.erase j)
  then exactRow d a b bits j l h.2.2.2.2
  else poly x y (l.erase j)

theorem omit_eq (x y : ℚ) (l : List ℕ) (j : ℕ) :
    get (skipOne x y l j) = qProduct x (y-x) (l.erase j) := by
  unfold skipOne
  dsimp only
  split
  · next h =>
    rw [exactRow_eq _ h.2.1 h.2.2.2.1]
    exact get_packed (same h.1 h.2.1 h.2.2.1) _
  · exact get_poly _ _ _

def removed (x y : ℚ) (l : List ℕ) (j : ℕ) : Row :=
  match l with
  | [] => poly x y []
  | k::ks => if k=j then poly x y ks else
      linear (ks.erase j).length (skipOne x y ks j) (1-x/k) (1-y/k)

theorem removed_eq (x y : ℚ) (l : List ℕ) (j : ℕ) :
    get (removed x y l j) = qProduct x (y-x) (l.erase j) := by
  cases l with
  | nil => exact get_poly x y []
  | cons k ks =>
    by_cases h : k=j
    · subst j; simpa [removed] using get_poly x y ks
    rw [removed,ite_eq_right h,get_linear,omit_eq,List.erase_cons_tail (by simpa using h)]
    unfold qProduct
    rw [qRows,tabulateRow_eq,show x+(y-x)=y by ring]
end Trim
end Whitney.Maximum.Flow.Q.RowsInt

