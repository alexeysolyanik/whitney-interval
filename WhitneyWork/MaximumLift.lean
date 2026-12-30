import WhitneyLean
import WhitneyWork.SendovPacking
import WhitneyWork.MaximumRows

open Finset Whitney.Sendov
namespace Whitney.Maximum.Mesh

/-- Two unsigned packed vectors represent a signed identity. -/
def Lift (V : ℕ → ℝ) (s : ℤ) (b : ℕ) (u : ℝ) : Prop :=
  ∃ p q : ℕ, ∃ x y : ℝ, Represents V p b x ∧ Represents V q b y ∧
    s = (p:ℤ)-q ∧ u = x-y

variable {V : ℕ → ℝ} {a b : ℕ} {u v : ℝ} {p q : ℤ}

theorem Lift.tight (h : Lift V 0 b u) (hb : b < 2^80) : u = 0 := by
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

theorem Lift.unitVal (V : ℕ → ℝ) {i : ℕ} (hi : i < 4096) :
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

end Whitney.Maximum.Mesh
