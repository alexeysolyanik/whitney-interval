import WhitneyLean
import WhitneyWork.SendovPeak

/-! Three elementary intervals. Every progression and each remaining
argument is shown explicitly. These proofs do not read the data files. -/
namespace Whitney.Sendov

set_option maxHeartbeats 600000 in
theorem quarter_bound : Covered 4 2 1 1 := by
  intro g w M H x hx hM
  obtain ⟨hl,hu⟩ := hx
  norm_num at hl hu ⊢
  have E := H.row (a := 2*x-1/2) (b := x) (c := 1/2) (d := 1-x)
    (by constructor <;> linarith) (by constructor <;> linarith) (by ring) (by ring)
  have A := H.size (2*x-1/2) (by constructor <;> linarith)
  have B := H.size (1-x) (by constructor <;> linarith)
  rw [H.middle] at E
  rw [abs_le] at A B E
  rcases le_total 0 (g x) with h|h
  · rw [abs_of_nonneg h] at hM; linarith
  · rw [abs_of_nonpos h] at hM; linarith

set_option maxHeartbeats 1500000 in
/-- The multipliers of the six rows are 39, 13, 18, 6, 6, 2. -/
theorem six_one_bound : Covered 6 4 28 23 := by
  intro g w M H x hx hM
  obtain ⟨hl,hu⟩ := hx
  norm_num at hl hu ⊢
  have r1 := H.row (a := 0) (b := x) (c := 2*x) (d := 3*x)
    (by constructor <;> norm_num) (by constructor <;> linarith) (by ring) (by ring)
  have r2 := H.row (a := x) (b := 2*x) (c := 3*x) (d := 4*x)
    (by constructor <;> linarith) (by constructor <;> linarith) (by ring) (by ring)
  have r3 := H.row (a := 4*x-1/2) (b := 2*x) (c := 1/2) (d := 1-2*x)
    (by constructor <;> linarith) (by constructor <;> linarith) (by ring) (by ring)
  have r4 := H.row (a := 3*x-1/2) (b := 2*x) (c := x+1/2) (d := 1)
    (by constructor <;> linarith) (by constructor <;> norm_num) (by ring) (by ring)
  have r5 := H.row (a := 4*x) (b := x+1/2) (c := 1-2*x) (d := 3/2-5*x)
    (by constructor <;> linarith) (by constructor <;> linarith) (by ring) (by ring)
  have r6 := H.row (a := 9*x-3/2) (b := 2*x) (c := 3/2-5*x) (d := 3-12*x)
    (by constructor <;> linarith) (by constructor <;> linarith) (by ring) (by ring)
  have A := H.size (9*x-3/2) (by constructor <;> linarith)
  have B := H.size (3-12*x) (by constructor <;> linarith)
  have C := H.size (3*x-1/2) (by constructor <;> linarith)
  have D := H.size (4*x-1/2) (by constructor <;> linarith)
  have E := H.size (4*x) (by constructor <;> linarith)
  rw [H.first] at r1
  rw [H.middle] at r3
  rw [H.last] at r4
  rw [abs_le] at r1 r2 r3 r4 r5 r6 A B C D E
  rcases le_total 0 (g x) with h|h
  · rw [abs_of_nonneg h] at hM; linarith
  · rw [abs_of_nonpos h] at hM; linarith

set_option maxHeartbeats 1500000 in
/-- The multipliers are 9, 3, 4, 2, 1, 1. -/
theorem six_two_bound : Covered 8 6 5 4 := by
  intro g w M H x hx hM
  obtain ⟨hl,hu⟩ := hx
  norm_num at hl hu ⊢
  have r1 := H.row (a := 0) (b := x) (c := 2*x) (d := 3*x)
    (by constructor <;> norm_num) (by constructor <;> linarith) (by ring) (by ring)
  have r2 := H.row (a := x) (b := 2*x) (c := 3*x) (d := 4*x)
    (by constructor <;> linarith) (by constructor <;> linarith) (by ring) (by ring)
  have r3 := H.row (a := 4*x-1/2) (b := 2*x) (c := 1/2) (d := 1-2*x)
    (by constructor <;> linarith) (by constructor <;> linarith) (by ring) (by ring)
  have r4 := H.row (a := 0) (b := 2*x) (c := 4*x) (d := 6*x)
    (by constructor <;> norm_num) (by constructor <;> linarith) (by ring) (by ring)
  have r5 := H.row (a := 6*x-1/2) (b := 4*x) (c := 2*x+1/2) (d := 1)
    (by constructor <;> linarith) (by constructor <;> norm_num) (by ring) (by ring)
  have r6 := H.row (a := 6*x) (b := 2*x+1/2) (c := 1-2*x) (d := 3/2-6*x)
    (by constructor <;> linarith) (by constructor <;> linarith) (by ring) (by ring)
  have A := H.size (4*x-1/2) (by constructor <;> linarith)
  have B := H.size (1-2*x) (by constructor <;> linarith)
  have C := H.size (6*x) (by constructor <;> linarith)
  have D := H.size (6*x-1/2) (by constructor <;> linarith)
  have E := H.size (3/2-6*x) (by constructor <;> linarith)
  rw [H.first] at r1 r4
  rw [H.middle] at r3
  rw [H.last] at r5
  rw [abs_le] at r1 r2 r3 r4 r5 r6 A B C D E
  rcases le_total 0 (g x) with h|h
  · rw [abs_of_nonneg h] at hM; linarith
  · rw [abs_of_nonpos h] at hM; linarith

theorem Covered.weaken {p q a b c d : ℕ} (H : Covered q p a b)
    (h : (a:ℝ)/b ≤ (c:ℝ)/d) : Covered q p c d := by
  intro g w M E x hx hM
  exact (H g w M E x hx hM).trans (mul_le_mul_of_nonneg_right h E.nonneg)

theorem manual_cover : Covered 8 2 5 4 :=
  Covered.join six_two_bound (Covered.join
    (six_one_bound.weaken (by norm_num)) (quarter_bound.weaken (by norm_num)))

end Whitney.Sendov
