import WhitneyLean
import WhitneyWork.IntervalFastBands

/-! Common denominators for entire Bernstein rows.
Only the final comparison in each coordinate needs rational division. -/
namespace Whitney.Maximum.Flow.Q.RowsInt
open Whitney.Kryakin Shift Digits

structure Row where
  den : ℕ
  col : ℕ → ℤ
  pos : 0 < den

def get (p : Row) (i : ℕ) : ℚ := (p.col i : ℚ) / p.den

def base : Row := ⟨1, fun _ => 0, Nat.one_pos⟩

def scaleR (x : ℚ) (p : Row) : Row :=
  ⟨x.den*p.den,fun i => x.num*p.col i,Nat.mul_pos x.den_pos p.pos⟩

theorem get_scale (x : ℚ) (p : Row) (i : ℕ) :
    get (scaleR x p) i = x * get p i := by
  simp only [scaleR,get,Int.cast_mul,Nat.cast_mul,←div_mul_div_comm,Rat.num_div_den]

def absR (p : Row) : Row := ⟨p.den,fun i => |p.col i|,p.pos⟩

theorem get_abs (p : Row) (i : ℕ) : get (absR p) i = |get p i| := by
  simp [get,absR,abs_div]

def merge (p q : Row) : Row :=
  let d := p.den.lcm q.den
  ⟨d,fun i => ↑(d/p.den)*p.col i + ↑(d/q.den)*q.col i,Nat.lcm_pos p.pos q.pos⟩

theorem get_merge (p q : Row) (i : ℕ) :
    get (merge p q) i = get p i + get q i := by
  have lift (r : Row) {d : ℕ} (h : r.den ∣ d) (hd : 0 < d) :
      ((↑(d/r.den)*r.col i:ℤ):ℚ)/d = get r i := by
    have hr := r.pos
    have he := Nat.div_mul_cancel h
    have he' : ((d/r.den:ℕ):ℚ)*r.den = d := by exact_mod_cast he
    rw [Int.cast_mul,Int.cast_natCast,get]
    field_simp
    linear_combination (r.col i:ℚ)*he'
  simp only [merge,get,Int.cast_add,add_div]
  exact congrArg₂ (·+·) (lift p (Nat.dvd_lcm_left _ _) (Nat.lcm_pos p.pos q.pos))
    (lift q (Nat.dvd_lcm_right _ _) (Nat.lcm_pos p.pos q.pos))

def sumR (p : ℕ → Row) : List ℕ → Row
  | [] => base
  | j::l => merge (p j) (sumR p l)

theorem get_sum (p : ℕ → Row) (l : List ℕ) (i : ℕ) :
    get (sumR p l) i = total l (fun j => get (p j) i) := by
  induction l with
  | nil => simp [sumR,total,base,get]
  | cons j l ih => simp only [sumR,get_merge,ih,total,List.map_cons,List.sum_cons]

def linear (d : ℕ) (p : Row) (a b : ℚ) : Row :=
  ⟨p.den*a.den*b.den,fun i =>
    (if i ≤ d then a.num*b.den*p.col i else 0) +
    (if 0 < i then b.num*a.den*p.col (i-1) else 0),
    Nat.mul_pos (Nat.mul_pos p.pos a.den_pos) b.den_pos⟩

theorem get_linear (d : ℕ) (p : Row) (a b : ℚ) :
    get (linear d p a b) = qLinear d (get p) a b := by
  funext i
  have hp := p.pos
  have ha := a.den_pos
  have hb := b.den_pos
  have h₁ : (a.num:ℚ) = a * a.den := (div_eq_iff (by positivity : (a.den:ℚ) ≠ 0)).mp (Rat.num_div_den a)
  have h₂ : (b.num:ℚ) = b * b.den := (div_eq_iff (by positivity : (b.den:ℚ) ≠ 0)).mp (Rat.num_div_den b)
  simp only [linear,qLinear,get,Int.cast_add,apply_ite Int.cast,Int.cast_mul,Int.cast_natCast,
    Int.cast_zero,Nat.cast_mul,h₁,h₂]
  split_ifs <;> field_simp <;> ring

def diffR (d : ℕ) (p : Row) : Row :=
  ⟨p.den,fun i => ((i:ℤ)+1)*p.col (i+1)-((d:ℤ)+1-i)*p.col i,p.pos⟩

theorem get_diff (d : ℕ) (p : Row) :
    get (diffR d p) = qDiff d (get p) := by
  funext i
  simp only [qDiff,diffR,get,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one]
  ring

end Whitney.Maximum.Flow.Q.RowsInt
