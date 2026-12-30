import WhitneyLean
import WhitneyWork.IntervalChords

/-! A sum of integrated differences and a sum of unused point values.
All coefficients and costs are integers. -/
open Set Whitney.Kryakin
namespace Whitney.Maximum.Flow.Node

variable {n m k D : ℕ} {f : ℝ → ℝ}

structure Bill where
  key : ℤ
  size : ℕ
  cost : ℕ

def add (a b : Bill) : Bill := ⟨a.key+b.key,a.size+b.size,a.cost+b.cost⟩
def times (w : ℤ) (a : Bill) : Bill :=
  ⟨w*a.key,w.natAbs*a.size,w.natAbs*a.cost⟩

def Good (n m k : ℕ) (f : ℝ → ℝ) (x : Bill) : Prop :=
  ∃ v : ℝ, Lift (value m k f) x.key x.size v ∧ (scale m n:ℝ)*|v| ≤ x.cost

theorem Good.added {x y : Bill} (a : Good n m k f x) (b : Good n m k f y) :
    Good n m k f (add x y) := by
  obtain ⟨u,hu,ha⟩ := a
  obtain ⟨v,hv,hb⟩ := b
  refine ⟨_,hu.add hv,?_⟩
  simp only [add,Nat.cast_add]
  exact (mul_le_mul_of_nonneg_left (abs_add_le u v) (Nat.cast_nonneg _)).trans
    (by rw [mul_add];exact add_le_add ha hb)

theorem Good.multiplied {x : Bill} (a : Good n m k f x) (w : ℤ) :
    Good n m k f (times w x) := by
  obtain ⟨u,hu,ha⟩ := a
  refine ⟨_,hu.imul w,?_⟩
  simp only [times,Nat.cast_mul,abs_mul]
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)

def part (w i : ℕ) := (w >>> (10*i)) % 1024
def sample (w : ℕ) := (w >>> 40) % 2 == 0
def coeff (w : ℕ) : ℤ :=
  if (w >>> 41) % 2 = 0 then (w >>> 42 : ℕ) else -((w >>> 42 : ℕ) : ℤ)

def base (n m k D w : ℕ) : Bill :=
  if sample w then ⟨unit (part w 0),1,price n m (part w 0)⟩
  else ⟨code n k D (part w 0) (part w 1) (part w 2) (part w 3),
        charge n D,scale m n * D⟩

def usable (n m k D w : ℕ) :=
  if sample w then decide (part w 0 ≤ m*n+2)
  else all (n+1) (checkCol n m k D (part w 0) (part w 1) (part w 2) (part w 3))

theorem base_sound (H : Normalized n f) (hn : 9 ≤ n) (hm : 0 < m)
    (hsize : m*n+2 < 1024) (hk : k ≤ m*n) {w : ℕ} (hw : usable n m k D w = true) :
    Good n m k f (base n m k D w) := by
  unfold base usable at *
  by_cases h : sample w = true
  · rw [ite_eq_left h] at hw ⊢
    have hg := of_decide_eq_true hw
    exact ⟨_,Lift.unitVal _ (hg.trans_lt hsize),price_bound hn hm hk H hg⟩
  · rw [ite_eq_right h] at hw ⊢
    obtain ⟨h₁,h₂⟩ := row_sound H hm hsize hw
    refine ⟨_,h₁,?_⟩
    simp only [Nat.cast_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂) (Nat.cast_nonneg _)

def total (n m k D : ℕ) : List ℕ → Bill
  | [] => ⟨0,0,0⟩
  | w::ws => add (times (coeff w) (base n m k D w)) (total n m k D ws)

theorem total_sound (H : Normalized n f) (hn : 9 ≤ n) (hm : 0 < m)
    (hsize : m*n+2 < 1024) (hk : k ≤ m*n) {ws : List ℕ}
    (hw : ws.all (usable n m k D) = true) : Good n m k f (total n m k D ws) := by
  induction ws with
  | nil => exact ⟨_,Lift.zero _,by simp [total]⟩
  | cons w ws ih =>
    rw [List.all_cons,Bool.and_eq_true] at hw
    exact ((base_sound H hn hm hsize hk hw.1).multiplied _).added (ih hw.2)

theorem Good.account {p : Bill} (h : Good n m k f p) {s b : ℕ} {z : ℤ} {y : ℝ}
    (hy : Lift (value m k f) z s y) (hz : p.key = z) (hs : p.size+s < 2^128)
    (hc : p.cost ≤ b) : (scale m n:ℝ)*|y| ≤ b := by
  obtain ⟨x,hx,he⟩ := h
  have hd := hx.sub hy
  rw [hz,sub_self] at hd
  rw [← sub_eq_zero.mp (hd.tight hs)]
  exact he.trans (by exact_mod_cast hc)

end Whitney.Maximum.Flow.Node
