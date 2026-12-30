import WhitneyLean
import WhitneyWork.MaximumBill
import WhitneyWork.KryakinPackingProof

/-! Sixteenth subdivisions for the first order of the finite check.
Adapt the coefficient packing proof of KryakinPackingProof. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Mid

def fineNat (a b : ℕ) : List ℕ → ℕ → ℕ
  | [], i => if i = 0 then 1 else 0
  | j::l, i =>
   (16*j-a) * fineNat a b l i +
   if i = 0 then 0 else (16*j-b)*fineNat a b l (i-1)



theorem fineNat_zero (a b : ℕ) (l : List ℕ) (i : ℕ) (hi : l.length < i) :
    fineNat a b l i = 0 := by
  induction l generalizing i with
  | nil => simp [fineNat,show i ≠ 0 by omega]
  | cons j l ih =>
    rw [List.length_cons] at hi
    simp [fineNat,ih i (by omega),ih (i-1) (by omega)]

theorem packed16_eval (a b X : ℕ) (l : List ℕ) :
    pack16 a b X l = ∑ i ∈ Finset.range (l.length+1), fineNat a b l i * X^i := by
  induction l with
  | nil => simp [pack16,fineNat]
  | cons j l ih =>
    rw [pack16,ih,add_mul,Finset.mul_sum,Finset.mul_sum,List.length_cons]
    simp only [fineNat,add_mul,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ _ (l.length+1)]
      simp [fineNat_zero a b l (l.length+1) (by omega),mul_assoc]
    · rw [Finset.sum_range_succ' _ (l.length+1)]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, zero_mul,
        add_zero,pow_succ]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem packed16_limit (a b : ℕ) {l : List ℕ} (hl : boundedIndices l) :
    pack16 a b 1 l ≤ (2^13)^l.length := by
  induction l with
  | nil => simp [pack16]
  | cons j l ih =>
    have hj := (hl j List.mem_cons_self).2
    rw [pack16,List.length_cons,pow_succ',mul_one]
    exact Nat.mul_le_mul (by omega) (ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)))

theorem fineNat_lt (a b : ℕ) {l : List ℕ} (hl : boundedIndices l)
    (i : ℕ) (hi : i ≤ l.length) : fineNat a b l i < base16 l := by
  have he := packed16_limit a b hl
  rw [packed16_eval] at he
  simp only [one_pow,mul_one] at he
  have hu := Finset.single_le_sum (f := fineNat a b l) (s := Finset.range (l.length+1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  refine lt_of_le_of_lt (hu.trans he) ?_
  unfold base16
  rw [← pow_mul,pow_succ]
  have : 0 < (2:ℕ)^(13*l.length) := by positivity
  omega

theorem scale16_pos {l : List ℕ} (hl : boundedIndices l) : 0 < scale16 l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons j l ih =>
    have hj := (hl j List.mem_cons_self).1
    have hh := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    rw [scale16]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hj) hh

theorem fineNat_eq {l : List ℕ} (hl : boundedIndices l) {a b : ℕ} (ha : a ≤ 16) (hb : b ≤ 16)
    {i : ℕ} (hi : i ≤ l.length) :
    (fineNat a b l i : ℚ) / scale16 l = qProduct ((a:ℚ)/16) (((b:ℚ)-a)/16) l i := by
  induction l generalizing i with
  | nil =>
    have he : i = 0 := by simpa using hi
    subst i
    simp [qProduct,qRows,tabulateRow_eq,scale16,fineNat]
  | cons j l ih =>
    have hj := (hl j List.mem_cons_self).1
    have ht : boundedIndices l := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    have hd : (scale16 l:ℚ) ≠ 0 := by exact_mod_cast (scale16_pos ht).ne'
    have hpos : (j:ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    rw [List.length_cons] at hi
    have hx : qProduct ((a:ℚ)/16) (((b:ℚ)-a)/16) (j::l) =
        qLinear l.length (qProduct ((a:ℚ)/16) (((b:ℚ)-a)/16) l)
          (1-(a:ℚ)/16/j) (1-((a:ℚ)/16+((b:ℚ)-a)/16)/j) := by
      unfold qProduct
      rw [qRows,tabulateRow_eq]
    rw [hx,scale16,fineNat,qLinear]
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
        rw [fineNat_zero a b l _ (by omega)]
        push_cast
        field_simp
        ring

theorem quick_eq {l : List ℕ} (hl : boundedIndices l) {a b : ℕ}
    (ha : a ≤ 16) (hb : b ≤ 16) :
    quick a b l = qProduct ((a:ℚ)/16) (((b:ℚ)-a)/16) l := by
  funext i
  simp only [quick]
  split
  · next hi =>
    have hX : 0 < base16 l := by unfold base16; positivity
    have he := digit_sum hX (fineNat a b l) (fineNat_lt a b hl) i hi
    rw [← packed16_eval,digitAt] at he
    rw [Nat.shiftRight_eq_div_pow,pow_mul,show 2^(13*l.length+1) = base16 l from rfl,he]
    exact fineNat_eq hl ha hb hi
  · rfl


end Mid
end Whitney.Maximum
