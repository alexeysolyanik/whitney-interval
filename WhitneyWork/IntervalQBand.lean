import WhitneyLean
import WhitneyWork.IntervalQNode

/-! Two comparisons on each band and the final cutoff. -/
open Set Whitney.Kryakin
namespace Whitney.Maximum.Flow.Q
open Shift
variable {n : ℕ} {a b l u v d c y : ℚ}

def qH (n : ℕ) := total (idx n) (fun j => 1/(j:ℚ))
def qPole (n : ℕ) (v : ℚ) := total (mainIndices n) (fun j => 1/((j:ℚ)-v))
theorem hsum_cast (n : ℕ) : (qH n:ℝ) = harmonicSum n := by
  rw [qH,total_cast _ (idx_clean n) (idx_set n),←harmonic_indices]
  simp [recip]

theorem pole_cast (n : ℕ) (v : ℚ) : (qPole n v:ℝ) = totalPole (support n) v := by
  rw [qPole,total_cast _ (mainIndices_nodup n) (mainIndices_set n)]
  simp [totalPole,support,pole]

def qRight (n k : ℕ) (u d y : ℚ) :=
  qVar n k u (1+d/u-d/n) (u*(prod (mainIndices n) u-prod (mainIndices n) y))

theorem band (hn : 9 ≤ n) (k : ℕ) (hc : leftCost n l d u)
    (ht : tailAt n u a) (hy : tailAt n y b)
    (bounds : 0 ≤ l ∧ 0 ≤ d ∧ 0 < u ∧ u ≤ 1/4 ∧ u ≤ v ∧ u*qH n ≤ 1/4 ∧ y = u+lineH n u*l)
    (cost : qRight n k u d y + a + b ≤ 12776/10000) : Rows n v l d := by
  have hp : (0:ℝ) ≤ l ∧ (0:ℝ) ≤ d ∧ (0:ℝ) < u ∧ (u:ℝ) ≤ ((1/4:ℚ):ℝ) ∧ (u:ℝ) ≤ v ∧
      (u:ℝ)*qH n ≤ ((1/4:ℚ):ℝ) ∧ (y:ℝ) = (u:ℝ)+lineH n u*(l:ℝ) := by exact_mod_cast bounds
  push_cast at hp
  rw [hsum_cast,h_cast] at hp
  obtain ⟨hl,hd,hu,hu',hv,hlen,he⟩ := hp
  rw [he] at hy
  have hr := Rat.cast_le (K:=ℝ) |>.mpr cost
  simp only [qRight,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,
    Rat.cast_one,Rat.cast_ofNat,var_cast hn,coeff_cast,he] at hr
  exact rows_one ⟨hl,hu,hu',hlen,hv,hc,right_finite hn hu (by linarith) hd ht hy k hr⟩

theorem finish (hn : 9 ≤ n) (ht : tailAt n v c)
    (rows : Rows n v ((0:ℚ):ℝ) ((1:ℚ):ℝ))
    (bounds : 0 < v ∧ v ≤ 1/2 ∧ v*qPole n v ≤ 1 ∧
      2*prod (mainIndices n) v+2*c ≤ 12776/10000) : FirstCell n := by
  have hp : (0:ℝ)<v ∧ (v:ℝ) ≤ ((1/2:ℚ):ℝ) ∧ (v:ℝ)*qPole n v ≤ 1 ∧
      2*(prod (mainIndices n) v:ℝ)+2*(c:ℝ) ≤ ((12776/10000:ℚ):ℝ) := by exact_mod_cast bounds
  push_cast at hp
  rw [pole_cast,coeff_cast] at hp
  rw [Rat.cast_zero,Rat.cast_one] at rows
  exact by_rows hn hp.1 hp.2.1 hp.2.2.1 ht hp.2.2.2 rows

end Whitney.Maximum.Flow.Q
