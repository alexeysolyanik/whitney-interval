import WhitneyLean
import WhitneyWork.IntervalPrices

/-! Charges for chords of the primitive, including a stationary point. -/
open Set Whitney.Kryakin
namespace Whitney.Maximum.Flow.Node

variable {n m k i j D : ℕ} {f : ℝ → ℝ}

def validCol (k D i j : ℕ) :=
  if i = j then decide (i = 0 ∨ i = k)
  else decide (((D:ℤ) / ((j:ℤ)-i))*((j:ℤ)-i) = D)

def chord (_k D i j : ℕ) : ℤ :=
  if i = j then D * unit (if i=0 then 0 else 1)
  else ((D:ℤ) / ((j:ℤ)-i)) * (unit (j+2)-unit (i+2))

theorem chord_sound (H : Normalized n f) (hm : 0 < m) (hsize : m*n+2 < 1024)
    (hi : i ≤ m*n) (hj : j ≤ m*n) (hc : validCol k D i j = true) :
    Lift (value m k f) (chord k D i j) (2*D)
      (D * lineMean f (i/m) (j/m)) := by
  unfold chord validCol at *
  by_cases h : i = j
  · rw [ite_eq_left h] at hc ⊢
    subst j
    rw [lineMean_self]
    have hl := (Lift.unitVal (value m k f)
      (show (if i=0 then 0 else 1) < 1024 by split <;> decide)).nmul D
    have he : value m k f (if i=0 then 0 else 1)=f (i/m) := by
      rcases of_decide_eq_true hc with h|h
      · simp [h,value]
      · subst i
        split <;> simp_all [value]
    rw [he] at hl
    exact hl.incB (b := 2*D) (by omega)
  · rw [ite_eq_right h] at hc ⊢
    let r := (D:ℤ)/((j:ℤ)-i)
    have he : r*((j:ℤ)-i)=D := of_decide_eq_true hc
    have hb : r.natAbs ≤ D := by
      have hh : 1 ≤ ((j:ℤ)-i).natAbs := by omega
      have hs := Nat.le_mul_of_pos_right r.natAbs hh
      rwa [← Int.natAbs_mul,he,Int.natAbs_natCast] at hs
    have ht := ((Lift.unitVal (value m k f) (show j+2<1024 by omega)).sub
      (Lift.unitVal (value m k f) (show i+2<1024 by omega))).imul r
    rw [value_shift,value_shift,← mul_sub,← H.lineMean_mul (coord_mem hm hi) (coord_mem hm hj),
      ← mul_assoc (m:ℝ),← sub_div,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),← mul_assoc,
      show (r:ℝ)*(j-i)=(D:ℝ) by exact_mod_cast he] at ht
    exact ht.incB (b := 2*D) (by omega)

def bin (n j : ℕ) : ℤ := (-1)^j * (n.choose j : ℤ)
def loc (a h j : ℕ) := a+j*h

def checkCol (n m k D a h b s j : ℕ) : Bool :=
  decide (loc a h j ≤ m*n ∧ loc b s j ≤ m*n ∧ (n.choose j ≤ 65536)) &&
    validCol k D (loc a h j) (loc b s j)

def code (n k D a h b s : ℕ) : ℤ :=
  isum (fun j => bin n j * chord k D (loc a h j) (loc b s j)) (n+1)

def all : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && all n p

theorem all_spec {M : ℕ} {p : ℕ → Bool} (h : all M p = true) :
    ∀ j < M, p j = true := by
  induction M with
  | zero => intro j hj;omega
  | succ M ih =>
    rw [all,Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|e
    · exact h.1
    · exact ih h.2 j e

def charge (n D : ℕ) := (n+1)*(65536*(2*D))

theorem row_sound {a b h s : ℕ} (H : Normalized n f)
    (hm : 0 < m) (hsize : m*n+2 < 1024)
    (hc : all (n+1) (checkCol n m k D a h b s) = true) :
    Lift (value m k f) (code n k D a h b s) (charge n D)
      (D * meanDifference n f (a/m) (h/m) (b/m) (s/m)) ∧
    |meanDifference n f (a/m) (h/m) (b/m) (s/m)| ≤ 1 := by
  have hh (j : ℕ) (hj : j ≤ n) := all_spec hc j (Nat.lt_succ_of_le hj)
  simp only [checkCol,Bool.and_eq_true,decide_eq_true_eq] at hh
  have eq (a h j : ℕ) : (a:ℝ)/m+j*((h:ℝ)/m) = (loc a h j : ℝ)/m := by
    simp [loc,add_div,mul_div_assoc]
  constructor
  · unfold meanDifference
    rw [Finset.mul_sum]
    refine Lift.sum (fun j hj => ?_)
    obtain ⟨⟨ha,hb,hj'⟩,hv⟩ := hh _ (Nat.le_of_lt_succ hj)
    have he := (chord_sound H hm hsize ha hb hv).imul (bin n j)
    have hz : (bin n j).natAbs = n.choose j := by simp [bin,Int.natAbs_mul]
    rw [hz,show (bin n j:ℝ)=(-1:ℝ)^j*(n.choose j:ℝ) by simp [bin] ] at he
    rw [eq,eq,mul_left_comm (D:ℝ)]
    exact he.incB (Nat.mul_le_mul_right _ hj')
  · refine H.meanDifference_bound (fun j hj => ?_) (fun j hj => ?_)
    · rw [eq]; exact coord_mem hm (hh j hj).1.1
    · rw [eq]; exact coord_mem hm (hh j hj).1.2.1

end Whitney.Maximum.Flow.Node
