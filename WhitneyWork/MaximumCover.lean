import WhitneyLean
import WhitneyWork.MaximumTriangles

/-! Covering the possible positions of the third and fourth contacts.
Coordinates are q and r in units of the first interval. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

open Mesh
variable {n s A B C g : ℕ}

theorem split_one
    (a : Tri n (2*s) (2*A) (2*B) 1) (b : Tri n (2*s) (2*A+1) (2*B+1) 1)
    (c : Tri n (2*s) (2*A) (2*B+1) 1) (d : Tri n (2*s) (2*A) (2*B+1) 2) :
    Tri n s A B 1 := by
  intro f T q r H hq hq' hr hr' h _
  specialize h rfl
  by_cases hu : 2*(s:ℝ)*q ≤ 2*A+1
  · by_cases hv : 2*(s:ℝ)*r ≤ 2*B+1
    · apply a H <;> push_cast <;> first | linarith | intro; contradiction | intro; linarith
    · rcases le_total (2*(s:ℝ)*q-2*A) (2*(s:ℝ)*r-(2*B+1)) with ht|ht
      · apply c H <;> push_cast <;> first | linarith | intro; contradiction | intro; linarith
      · apply d H <;> push_cast <;> first | linarith | intro; contradiction | intro; linarith
  · apply b H <;> push_cast <;> first | linarith | intro; contradiction | intro; linarith

theorem split_two
    (a : Tri n (2*s) (2*A) (2*B) 2) (b : Tri n (2*s) (2*A+1) (2*B+1) 2)
    (c : Tri n (2*s) (2*A+1) (2*B) 1) (d : Tri n (2*s) (2*A+1) (2*B) 2) :
    Tri n s A B 2 := by
  intro f T q r H hq hq' hr hr' _ h
  specialize h rfl
  by_cases hv : 2*(s:ℝ)*r ≤ 2*B+1
  · by_cases hu : 2*(s:ℝ)*q ≤ 2*A+1
    · apply a H <;> push_cast <;> first | linarith | intro; contradiction | intro; linarith
    · rcases le_total (2*(s:ℝ)*q-(2*A+1)) (2*(s:ℝ)*r-2*B) with ht|ht
      · apply c H <;> push_cast <;> first | linarith | intro; contradiction | intro; linarith
      · apply d H <;> push_cast <;> first | linarith | intro; contradiction | intro; linarith
  · apply b H <;> push_cast <;> first | linarith | intro; contradiction | intro; linarith

def Above (n s A B : ℕ) : Prop :=
  ∀ ⦃f : ℝ → ℝ⦄ ⦃T q r : ℝ⦄, Quad n f T q r →
    A ≤ s*q → s*q ≤ A+1 → B ≤ s*r → False

theorem step_up (a : Tri n s A B 1) (b : Tri n s A B 2)
    (c : Above n s A (B+1)) : Above n s A B := by
  intro f T q r H hq hq' hr
  rcases le_total (s*r) (B+1) with hv|hv
  · rcases le_total (s*q-A) (s*r-B) with h|h
    · exact a H hq hq' hr hv (fun _ => h) (by simp)
    · exact b H hq hq' hr hv (by simp) (fun _ => h)
  · exact c H hq hq' (by push_cast;exact hv)

theorem low_out (hs : 0 < s) (h : 18*(B+1) ≤ alpha n*A) : Tri n s A B g := by
  intro f T q r H hq _ _ hr _ _
  have h₁ : (18:ℝ)*(B+1) ≤ alpha n * (A:ℝ) := by exact_mod_cast h
  have h₂ := mul_lt_mul_of_pos_left H.gap (show (0:ℝ) < s by positivity)
  linarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (alpha n))]

def ceilingOK (n s A B : ℕ) : Bool :=
  if n = 5 then Nat.ble (s*limit n) (A+B) else Nat.ble (2*s*limit n) (beta n*B)

theorem high_out (hs : 0 < s) (h : ceilingOK n s A B = true) : Above n s A B := by
  intro f T q r H hq _ hr
  have h₁ := mul_lt_mul_of_pos_left H.top (show (0:ℝ) < s by positivity)
  have he : (0:ℝ) ≤ s := by positivity
  unfold ceilingOK at h
  split at h
  · next hn =>
    rw [Nat.ble_eq] at h
    have hh : (s:ℝ)*limit n ≤ A+B := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left (H.end5 hn) he]
  · next hn =>
    rw [Nat.ble_eq] at h
    have hh : 2*(s:ℝ)*limit n ≤ beta n * (B:ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left (H.end6 hn) he,
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (beta n))]

theorem Above.triangle (h : Above n s A B) : Tri n s A B g :=
  fun _ _ _ _ H hq hq' hr _ _ _ => h H hq hq' hr

theorem only_three (hs : 0 < s) (ht : if n = 5 then C ≤ A+B else 2*(C+1) ≤ beta n*B)
    (hv : (⟨2,2*C+1,0,2*s,2*A+1,1023⟩ : Mesh).Verified n) : Above n s A B := by
  intro f T q r H hq hq' hr
  let u := s*q-A
  have hp : (0:ℝ) < s := by positivity
  have hu : 0 ≤ u := sub_nonneg.mpr hq
  have hu' : u ≤ 1 := by unfold u;linarith
  have hh : (C:ℝ)+u ≤ s*T := by
    split at ht
    · next hn =>
      have he : (C:ℝ) ≤ A+B := by exact_mod_cast ht
      unfold u
      linarith [mul_le_mul_of_nonneg_left (H.end5 hn) hp.le]
    · next hn =>
      have he : 2*((C:ℝ)+1) ≤ beta n * (B:ℝ) := by exact_mod_cast ht
      linarith [mul_le_mul_of_nonneg_left (H.end6 hn) hp.le,
        mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (beta n))]
  have hsize : 2*C+1 ≤ 1020 := by
    obtain ⟨a,b,c,d,rows,h⟩ := hv
    simp only [check,Bool.and_eq_true,Nat.ble_eq] at h
    exact h.1.1.1.2
  apply impossible hv H.hn (H.sig.stretch hp) hu hu' le_rfl (by simp) (by simp)
  · change nodeAt 2 u 1 (2*C+1) ≤ _
    rw [node_at (by decide) _ (by decide)]
    simpa using hh
  · simpa [nodeAt] using H.first
  · change f (nodeAt 2 u 1 (2*s)/s) = -1
    rw [nodeAt,Nat.mul_div_cancel_left _ (by decide)]
    simpa [div_self hp.ne'] using H.next
  · intro _
    change f (nodeAt 2 u 1 (2*A+1)/s) = 1
    rw [node_at (by decide) _ (by decide)]
    simp [u,mul_div_cancel_left₀ _ hp.ne',H.third]
  · change 1023 ≤ 2*C+1 → _
    omega

def Tail (n k : ℕ) : Prop :=
  ∀ ⦃f : ℝ → ℝ⦄ ⦃T q r : ℝ⦄, Quad n f T q r → k ≤ q → False

theorem end_strip {k : ℕ} (h : if n = 5 then 18*limit n ≤ (alpha n+18)*k
    else 36*limit n ≤ beta n*alpha n*k) : Tail n k := by
  intro f T q r H hq
  have ha := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (alpha n))
  split at h
  · next hn =>
    have hh : 18*(limit n:ℝ) ≤ (alpha n+18)*(k:ℝ) := by exact_mod_cast h
    linarith [H.gap,H.top,H.end5 hn]
  · next hn =>
    have hh : 36*(limit n:ℝ) ≤ beta n*(alpha n:ℝ)*k := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left (ha.trans H.gap.le) (Nat.cast_nonneg (beta n)),
      H.top,H.end6 hn]

theorem strip (hl : 18*B ≤ alpha n*A) (h : Above n 1 A B) (h' : Tail n (A+1)) :
    Tail n A := by
  intro f T q r H hq
  have hh : 18*(B:ℝ) ≤ alpha n*(A:ℝ) := by exact_mod_cast hl
  rcases le_total q (A+1) with he|he
  · apply h H <;> push_cast <;> linarith [H.gap,mul_le_mul_of_nonneg_left hq
      (Nat.cast_nonneg (alpha n))]
  · exact h' H (by push_cast;exact he)

end Whitney.Maximum
