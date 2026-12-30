import WhitneyLean
import WhitneyWork.IntervalWhole

namespace Whitney.Maximum.Flow.Q.RowsInt
open Whitney.Kryakin Shift Digits

theorem product_last (x h : ℚ) (l : List ℕ) (i : ℕ) (hi : l.length ≤ i) :
    qProduct x h l l.length = qProduct x h l i := by
  induction l generalizing i with
  | nil => simp [qProduct,qRows,tabulateRow_eq]
  | cons j l ih =>
    rw [List.length_cons] at hi
    have he : qProduct x h (j::l) = qLinear l.length (qProduct x h l)
        (1-x/j) (1-(x+h)/j) := by
      unfold qProduct
      rw [qRows,tabulateRow_eq]
    rw [he,List.length_cons]
    simp only [qLinear, ite_eq_right (by omega : ¬ i ≤ l.length),
      ite_eq_right (by omega : ¬ l.length+1 ≤ l.length), ite_eq_left (by omega : 0 < i),
      ite_eq_left (by omega : 0 < l.length+1),Nat.add_sub_cancel]
    rw [ih (i-1) (by omega)]

def packed (d a b bits : ℕ) (l : List ℕ) (h : 0 < Digits.scaleProd d l) : Row :=
  ⟨Digits.scaleProd d l, fun i =>
   ↑(((Digits.packedProd d a b (2^bits) l) >>> (bits*(min i l.length))) % (2^bits)),h⟩

theorem get_packed {d a b bits : ℕ} {l : List ℕ} {x y : ℚ}
    (h : admissible d a b bits x y l = true) (hp : 0 < Digits.scaleProd d l) :
    get (packed d a b bits l hp) = qProduct x (y-x) l := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hd,hx,hy,hu⟩,hl⟩ := h
  have he : Digits.extract d a b bits l = qProduct x (y-x) l := by
    rw [Digits.extract_eq hl hd hu,hx,hy,sub_div]
  funext i
  have hh := congrFun he (min i l.length)
  simp only [Digits.extract,ite_eq_left (min_le_right i l.length)] at hh
  simp only [packed,get,Int.cast_natCast,hh]
  rcases le_total i l.length with hi|hi
  · rw [min_eq_left hi]
  · rw [min_eq_right hi,product_last _ _ l i hi]

def poly (x y : ℚ) : List ℕ → Row
  | [] => ⟨1,fun _ => 1,Nat.one_pos⟩
  | j::l =>
    let d := x.den.lcm y.den
    let a := x.num.toNat*(d/x.den)
    let b := y.num.toNat*(d/y.den)
    let bits := (Digits.packedProd d a b 1 (j::l)).log2+1
    if h : admissible d a b bits x y (j::l) = true ∧ 0 < Digits.scaleProd d (j::l)
    then packed d a b bits (j::l) h.2
    else linear l.length (poly x y l) (1-x/j) (1-y/j)

theorem get_poly (x y : ℚ) (l : List ℕ) :
    get (poly x y l) = qProduct x (y-x) l := by
  induction l with
  | nil => funext i; simp [get,poly,qProduct,qRows,tabulateRow_eq]
  | cons j l ih =>
    rw [poly]
    dsimp only
    split
    · next h => exact get_packed h.1 h.2
    · rw [get_linear,ih]
      unfold qProduct
      rw [qRows,tabulateRow_eq,show x+(y-x)=y by ring]

end Whitney.Maximum.Flow.Q.RowsInt
