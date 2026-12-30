import WhitneyLean
import WhitneyWork.IntervalQBand

/-! Integer multiplication of Bernstein polynomials with rational endpoints.
The check at X = 1 bounds the sum of *all* digits. When a factor
changes sign it is taken out before the positive product is formed. -/
namespace Whitney.Maximum.Flow.Q.Digits
open Whitney.Kryakin

variable {d a b : ℕ}

def scaleProd (d : ℕ) : List ℕ → ℕ
  | [] => 1
  | j::l => (d*j)*scaleProd d l

def packedProd (d : ℕ) (a b X : ℕ) : List ℕ → ℕ
  | [] => 1
  | j::l => ((d*j-a)+(d*j-b)*X)*packedProd d a b X l

def coeffNat (d a b : ℕ) : List ℕ → ℕ → ℕ
  | [], i => if i = 0 then 1 else 0
  | j::l, i =>
   (d*j-a) * coeffNat d a b l i +
   if i = 0 then 0 else (d*j-b)*coeffNat d a b l (i-1)


def valid (d a b : ℕ) (l : List ℕ) := ∀ j ∈ l, 1 ≤ j ∧ a ≤ d*j ∧ b ≤ d*j

theorem coeffNat_zero (d a b : ℕ) (l : List ℕ) (i : ℕ) (hi : l.length < i) :
    coeffNat d a b l i = 0 := by
  induction l generalizing i with
  | nil => simp [coeffNat,show i ≠ 0 by omega]
  | cons j l ih =>
    rw [List.length_cons] at hi
    simp [coeffNat,ih i (by omega),ih (i-1) (by omega)]

theorem packed_eval (a b X : ℕ) (l : List ℕ) :
    packedProd d a b X l = ∑ i ∈ Finset.range (l.length+1), coeffNat d a b l i * X^i := by
  induction l with
  | nil => simp [packedProd,coeffNat]
  | cons j l ih =>
    rw [packedProd,ih,add_mul,Finset.mul_sum,Finset.mul_sum,List.length_cons]
    simp only [coeffNat,add_mul,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ _ (l.length+1)]
      simp [coeffNat_zero d a b l (l.length+1) (by omega),mul_assoc]
    · rw [Finset.sum_range_succ' _ (l.length+1)]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, zero_mul,
        add_zero,pow_succ]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem scaleProd_pos (hd₀ : 0 < d) {l : List ℕ} (hl : valid d a b l) : 0 < scaleProd d l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons j l ih =>
    have ⟨hj,ha,hb⟩ := hl j List.mem_cons_self
    have hh := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    rw [scaleProd]
    exact Nat.mul_pos (Nat.mul_pos hd₀ hj) hh

theorem coeffNat_eq {l : List ℕ} (hl : valid d a b l) (hd₀ : 0 < d)
    {i : ℕ} (hi : i ≤ l.length) :
    (coeffNat d a b l i : ℚ) / scaleProd d l = qProduct ((a:ℚ)/d) (((b:ℚ)-a)/d) l i := by
  induction l generalizing i with
  | nil =>
    have he : i = 0 := by simpa using hi
    subst i
    simp [qProduct,qRows,tabulateRow_eq,scaleProd,coeffNat]
  | cons j l ih =>
    have ⟨hj,ha,hb⟩ := hl j List.mem_cons_self
    have ht : valid d a b l := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    have hd : (scaleProd d l:ℚ) ≠ 0 := by exact_mod_cast (scaleProd_pos hd₀ ht).ne'
    have hdpos : (d:ℚ) ≠ 0 := by exact_mod_cast hd₀.ne'
    have hpos : (j:ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    rw [List.length_cons] at hi
    have hx : qProduct ((a:ℚ)/d) (((b:ℚ)-a)/d) (j::l) =
        qLinear l.length (qProduct ((a:ℚ)/d) (((b:ℚ)-a)/d) l)
          (1-(a:ℚ)/d/j) (1-((a:ℚ)/d+((b:ℚ)-a)/d)/j) := by
      unfold qProduct
      rw [qRows,tabulateRow_eq]
    rw [hx,scaleProd,coeffNat,qLinear]
    cases i with
    | zero =>
      simp only [Nat.zero_le,ite_true,lt_self_iff_false,ite_false,add_zero]
      rw [← ih ht (Nat.zero_le _),Nat.cast_mul,Nat.cast_sub (by omega)]
      push_cast
      field_simp
    | succ k =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.succ_pos,ite_true,Nat.add_sub_cancel]
      rw [← ih ht (show k ≤ l.length by omega)]
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast
      split
      · next h =>
        rw [← ih ht h]
        field_simp
        ring
      · next h =>
        rw [coeffNat_zero d a b l _ (by omega)]
        push_cast
        field_simp
        ring


def extract (d a b bits : ℕ) (l : List ℕ) (i : ℕ) : ℚ :=
  let X := 2^bits
  if i ≤ l.length then
    (((packedProd d a b X l >>> (bits*i)) % X : ℕ) : ℚ) / scaleProd d l
  else qProduct ((a:ℚ)/d) (((b:ℚ)-a)/d) l i

theorem extract_eq {l : List ℕ} {bits : ℕ} (hl : valid d a b l)
    (hd : 0 < d) (hu : packedProd d a b 1 l < 2^bits) :
    extract d a b bits l = qProduct ((a:ℚ)/d) (((b:ℚ)-a)/d) l := by
  rw [packed_eval] at hu
  simp only [one_pow,mul_one] at hu
  have hh (i : ℕ) (hi : i ≤ l.length) : coeffNat d a b l i < 2^bits :=
    lt_of_le_of_lt (Finset.single_le_sum (f:=coeffNat d a b l)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) hu
  funext i
  simp only [extract]
  split
  · next hi =>
    have he := digit_sum (show 0 < (2:ℕ)^bits by positivity) (coeffNat d a b l) hh i hi
    rw [← packed_eval,digitAt] at he
    rw [Nat.shiftRight_eq_div_pow,pow_mul,he]
    exact coeffNat_eq hl hd hi
  · rfl

def admissible (d a b bits : ℕ) (x y : ℚ) (l : List ℕ) :=
  decide (0 < d ∧ x = (a:ℚ)/d ∧ y = (b:ℚ)/d ∧ packedProd d a b 1 l < 2^bits) &&
  l.all (fun j => decide (1 ≤ j ∧ a ≤ d*j ∧ b ≤ d*j))

def block (x y : ℚ) (l : List ℕ) :=
  let d := x.den.lcm y.den
  let a := x.num.toNat*(d/x.den)
  let b := y.num.toNat*(d/y.den)
  let bits := (packedProd d a b 1 l).log2+1
  if admissible d a b bits x y l then extract d a b bits l else qProduct x (y-x) l

theorem block_eq (x y : ℚ) (l : List ℕ) : block x y l = qProduct x (y-x) l := by
  unfold block
  generalize Nat.lcm x.den y.den = d
  dsimp only
  generalize x.num.toNat*(d/x.den) = a
  generalize y.num.toNat*(d/y.den) = b
  split
  · next h =>
    simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    obtain ⟨⟨hd,hx,hy,hu⟩,hl⟩ := h
    rw [extract_eq hl hd hu,hx,hy,sub_div]
  · rfl

def product (x y : ℚ) : List ℕ → ℕ → ℚ
  | [] => block x y []
  | j::l => qLinear l.length (block x y l) (1-x/j) (1-y/j)

theorem product_eq (x y : ℚ) (l : List ℕ) :
    product x y l = qProduct x (y-x) l := by
  cases l with
  | nil => exact block_eq _ _ _
  | cons j l =>
    rw [product,block_eq]
    unfold qProduct
    rw [qRows,tabulateRow_eq,show x+(y-x)=y by ring]

end Whitney.Maximum.Flow.Q.Digits
