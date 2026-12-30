import WhitneyLean
import WhitneyWork.MaximumMesh

/-! Position of the first four alternating values. The first interval
is scaled to one. Each unit square is divided along its main diagonal. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

open Mesh
def alpha (n : ℕ) : ℕ := if n = 8 then 25 else 27
def beta (n : ℕ) := if n = 6 then 4 else if n = 7 then 5 else 7
def limit (n : ℕ) := if n = 5 then 54 else if n = 6 then 66 else if n = 7 then 85 else 105

structure Quad (n : ℕ) (f : ℝ → ℝ) (T q r : ℝ) : Prop where
  hn : n ≤ 8
  sig : Signal n f T
  pos : 1 < q
  gap : alpha n * q < 18*r
  top : T < limit n
  end5 : n = 5 → q+r ≤ T
  end6 : n ≠ 5 → beta n * r ≤ 2*T
  first : f 0 = 1
  next : f 1 = -1
  third : f q = 1
  fourth : f r = -1

variable {n s A B g : ℕ} {f : ℝ → ℝ} {T q r : ℝ}

theorem Signal.stretch (H : Signal n f T) {s : ℝ} (hs : 0 < s) :
    Signal n (fun t => f (t/s)) (s*T) := by
  have he := H.change (c := 1) (by simp) s⁻¹ 0 (s*T) (by
    intro x hx
    rw [add_zero,← div_eq_inv_mul]
    exact ⟨div_nonneg hx.1 hs.le,(div_le_iff₀ hs).mpr (by rw [mul_comm]; exact hx.2)⟩)
  simpa only [one_mul,add_zero,← div_eq_inv_mul] using he

def Tri (n s A B g : ℕ) : Prop :=
  ∀ ⦃f : ℝ → ℝ⦄ ⦃T q r : ℝ⦄, Quad n f T q r →
    A ≤ s*q → s*q ≤ A+1 → B ≤ s*r → s*r ≤ B+1 →
    (g = 1 → s*q-A ≤ s*r-B) → (g = 2 → s*r-B ≤ s*q-A) → False

def roof (n A B : ℕ) := if n = 5 then A+B else beta n * B / 2

theorem Quad.roof_bound (H : Quad n f T q r) (s A B : ℕ)
    (hx : 0 ≤ s*q-A) (hy : 0 ≤ s*r-B) :
    roof n A B + max (s*q-A) (s*r-B) ≤ s*T ∨
      (n ≠ 5 ∧ (roof n A B:ℝ) + (s*r-B) ≤ s*T) := by
  unfold roof
  by_cases hn : n = 5
  · left
    rw [ite_eq_left hn,Nat.cast_add]
    have hh := mul_le_mul_of_nonneg_left (H.end5 hn) (Nat.cast_nonneg s)
    rcases le_total (s*q-A) (s*r-B) with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · right
    refine ⟨hn,?_⟩
    rw [ite_eq_right hn]
    have hv : (2:ℝ) * ((beta n * B / 2:ℕ):ℝ) ≤ beta n * (B:ℝ) := by
      exact_mod_cast Nat.mul_div_le (beta n * B) 2
    have hβ : (2:ℝ) ≤ beta n := by
      exact_mod_cast (show 2 ≤ beta n by unfold beta; split_ifs <;> decide)
    linarith [mul_le_mul_of_nonneg_left (H.end6 hn) (Nat.cast_nonneg s),
      mul_le_mul_of_nonneg_right hβ hy]

theorem triangle (hs : 0 < s) (hg : g = 1 ∨ g = 2)
    (hv : (⟨3,if n = 5 then 3*(A+B)+2 else 3*roof n A B+(3-g),
      0,3*s,3*A+g,3*B+(3-g)⟩ : Mesh).Verified n) : Tri n s A B g := by
  intro f T q r H hq hq' hr hr' h₁ h₂
  let u := s*q-A
  let v := s*r-B
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  have htop : nodeAt 3 (min u v) (max u v)
      (if n = 5 then 3*(A+B)+2 else 3*roof n A B+(3-g)) ≤ s*T := by
    have hh := H.roof_bound s A B (by linarith) (by linarith)
    by_cases hn : n = 5
    · rw [ite_eq_left hn,node_at (by decide) _ (by decide)]
      norm_num
      have ht := hh.resolve_right (fun h => h.1 hn)
      simpa only [roof,hn,ite_true,Nat.cast_add,u,v] using ht
    · rw [ite_eq_right hn,node_at (by decide) _ (by omega)]
      rcases hh with hh|hh
      · apply le_trans _ hh
        gcongr
        rcases hg with rfl|rfl <;> norm_num [u,v]
      · rcases hg with rfl|rfl
        · simpa [max_eq_right (show u ≤ v from h₁ rfl)] using
            (show (roof n A B:ℝ)+v ≤ s*T from hh.2)
        · simpa [min_eq_right (show v ≤ u from h₂ rfl)] using
            (show (roof n A B:ℝ)+v ≤ s*T from hh.2)
  have ex : nodeAt 3 (min u v) (max u v) (3*A+g) = s*q := by
    rw [node_at (by decide) _ (by omega)]
    rcases hg with rfl|rfl
    · norm_num [min_eq_left (show u ≤ v from h₁ rfl)]
      unfold u;ring
    · norm_num [max_eq_left (show v ≤ u from h₂ rfl)]
      unfold u;ring
  have ey : nodeAt 3 (min u v) (max u v) (3*B+(3-g)) = s*r := by
    rw [node_at (by decide) _ (by omega)]
    rcases hg with rfl|rfl
    · norm_num [max_eq_right (show u ≤ v from h₁ rfl)]
      unfold v;ring
    · norm_num [min_eq_right (show v ≤ u from h₂ rfl)]
      unfold v;ring
  apply impossible hv H.hn (H.sig.stretch hp)
    (show 0 ≤ min u v from le_min (sub_nonneg.mpr hq) (sub_nonneg.mpr hr)) min_le_max
    (max_le (by unfold u;linarith) (by unfold v;linarith)) (by simp) (by simp) htop
  · simpa [nodeAt] using H.first
  · change f (nodeAt 3 (min u v) (max u v) (3*s)/s) = -1
    rw [nodeAt,Nat.mul_div_cancel_left _ (by decide)]
    simpa [div_self hp.ne'] using H.next
  · intro _
    change f (nodeAt 3 (min u v) (max u v) (3*A+g)/s) = 1
    rw [ex,mul_div_cancel_left₀ _ hp.ne',H.third]
  · intro _
    change f (nodeAt 3 (min u v) (max u v) (3*B+(3-g))/s) = -1
    rw [ey,mul_div_cancel_left₀ _ hp.ne',H.fourth]

end Whitney.Maximum
