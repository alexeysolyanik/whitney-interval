import WhitneyLean
import WhitneyWork.IntervalQuadrature

/-! Scale, denominator and the terms retained in the quadrature. -/
open Set MeasureTheory Whitney.Kryakin
open scoped Interval
namespace Whitney.Maximum.Flow.Node

variable {n m k D X R B W h E : ℕ} {f : ℝ → ℝ} {ws : List ℕ}
    {data : List (ℕ × ℕ)}

def above (n m k R X : ℕ) :=
  decide (k < m*middle n ∧
    (R:ℤ)*factors m k n*(m*middle n) ≤ (X:ℤ)*scale m n * ((m:ℤ)*middle n-k))

theorem above_phi (hn : 9 ≤ n) (hm : 0 < m) (h : above n m k R X = true) :
    R * phi n (k/m) ≤ (X:ℝ) := by
  obtain ⟨hl,he⟩ := of_decide_eq_true h
  have hh : (R:ℝ)*factors m k n*(m*middle n) ≤
      (X:ℝ)*scale m n * ((m:ℝ)*middle n-k) := by exact_mod_cast he
  rw [factors_cast hm,full_omitted (middle_index hn)] at hh
  have hv : (1:ℝ)-(k:ℝ)/m/middle n =
      ((m:ℝ)*middle n-k)/(m*middle n) := by
    have hp : 0 < middle n := (mem_indices.mp (middle_index hn)).1
    field_simp
  have hp : 0 < (m:ℝ)*middle n-k := sub_pos.mpr (by exact_mod_cast hl)
  have hc : 0 < (scale m n:ℝ) := by exact_mod_cast scale_pos hm n
  have hw : (0:ℝ) < m*middle n := lt_of_le_of_lt (by positivity) (sub_pos.mp hp)
  have hmid : 0 < middle n := (mem_indices.mp (middle_index hn)).1
  rw [hv] at hh
  apply le_of_mul_le_mul_right _ (mul_pos hc hp)
  unfold phi
  convert hh using 1
  · field_simp
  ring

def knotsOK (n m k D : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | h, _::t => all (n+1) (checkCol n m k D 0 h 0 (h+1)) && knotsOK n m k D (h+1) t

def gridCode (n k D : ℕ) : ℕ → List (ℕ × ℕ) → ℤ
  | _, [] => 0
  | h, (M,_)::t => M*code n k D 0 h 0 (h+1)+gridCode n k D (h+1) t

def gridSize (n D : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (M,_)::t => M*charge n D+gridSize n D t

theorem grid_lift (H : Normalized n f) (hm : 0 < m) (hsize : m*n+2 < 1024)
    (hh : knotsOK n m k D h data = true) :
    Lift (value m k f) (gridCode n k D h data) (gridSize n D data)
      (D*approx n m f h data) := by
  induction data generalizing h with
  | nil => rw [approx,mul_zero];exact Lift.zero _
  | cons p data ih =>
    obtain ⟨M,w⟩ := p
    rw [knotsOK,Bool.and_eq_true] at hh
    have hg := ((row_sound H hm hsize hh.1).1.nmul M).add (ih hh.2)
    rw [Nat.cast_zero,zero_div,mul_left_comm (M:ℝ),← mul_add] at hg
    exact hg

def testRem (n m k D W X E B : ℕ) (data : List (ℕ × ℕ)) (ws : List ℕ) :=
  let p := total n m k D ws
  let R := D*W
  decide (9 ≤ n ∧ 0 < k ∧ k+data.length = m ∧ m*n+2 < 1024 ∧ 0 < R) &&
  below n m k R X && above n m k R (X+1) &&
  ws.all (usable n m k D) && knotsOK n m k D k data &&
  decide (p.key=pairKey R X + gridCode n k D k data ∧
    p.size+(R+X+gridSize n D data)<2^128 ∧
    1000000*(64*p.cost+scale m n*(D*E+64)) ≤ 64*scale m n*R*B)

theorem discrepancy (H : Normalized n f) (hn : 9 ≤ n) (hk : 0 < k)
    (hl : k+data.length = m) (he : errors n k W E data = true)
    (h₀ : below n m k (D*W) X = true) (h₁ : above n m k (D*W) (X+1) = true) :
    |(D:ℝ)*W * rem n f (k/m) -
       ((D:ℝ)*W*f (k/m)-X*f 0+D*approx n m f k data)| ≤ (D*(E:ℝ)+64)/64 := by
  rw [errors,Bool.and_eq_true,decide_eq_true_eq] at he
  have hm : 0 < m := by omega
  have e := gap_sum H hn hm hk le_rfl hl he.1
  rw [transform n W f hk (by omega : k ≤ m)] at e
  have h := below_phi hn hm h₀
  have h' := above_phi hn hm h₁
  push_cast at h h'
  have hg := uniform (by omega : 0 < n) H
    (show (0:ℝ) ∈ Icc (0:ℝ) n from ⟨le_rfl,by positivity⟩)
  have hc := mul_le_of_le_one_left (abs_nonneg (f 0))
    (show |(D:ℝ)*W*phi n (k/m)-X| ≤ 1 by rw [abs_le];constructor <;>linarith only [h,h'])
  have ht := hc.trans hg
  rw [← abs_mul,abs_le] at ht
  have he' := e.trans (div_le_div_of_nonneg_right
    (show (errorAll data:ℝ) ≤ E by exact_mod_cast he.2) (by norm_num))
  have hs := mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α:=ℝ) D)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D),← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D),abs_le] at hs
  rw [rem,abs_le]
  constructor <;> linarith only [hs,ht]

end Whitney.Maximum.Flow.Node
