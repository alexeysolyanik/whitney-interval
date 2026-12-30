import WhitneyLean
import WhitneyWork.MaximumBasic

/-! Discrete lower bounds for W₃. Place continuous trapezoids of radii
rᵢ at the points in the support of z. Only one radius per argument can
put that argument in an annulus between rᵢ/8 and rᵢ. -/
open scoped ENNReal
open Set Polynomial Filter
noncomputable section
namespace Whitney.Maximum

open Finset
structure Sample (z : ℤ → ℝ) (B : ℝ) : Prop where
  pos : 0 < B
  finite : ∃ S : Finset ℤ, ∀ k, k ∉ S → z k = 0
  lattice : ∀ k, z k ≠ 0 → ∃ j, k = 6*j
  size : ∀ k, |z k| ≤ B
  small : ∀ k, k ≠ 0 → 3*|z k| ≤ B
  step : ∀ a h : ℤ, 0 ≤ a → 0 ≤ h →
    |z a - 3*z (a+h) + 3*z (a+2*h) - z (a+3*h)| ≤ B

variable {z : ℤ → ℝ} {B r x y : ℝ} {S : Finset ℤ}
def width (i : ℕ) : ℝ := (1/8:ℝ)^(i+1)
theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity
theorem width_small (i : ℕ) : width i ≤ 1/8 := by
  simpa only [pow_one,width] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num) (Nat.le_add_left 1 i)

def bump (r t : ℝ) := max 0 (min 1 (2 - 2*|t|/r))
def spikes (z : ℤ → ℝ) (S : Finset ℤ) (r t : ℝ) :=
  ∑ k ∈ S, z k * bump r (t-k)
def Bad (r t : ℝ) : Prop := ∃ k : ℤ, r/8 < |t-k| ∧ |t-k| ≤ r

theorem spikes_cont (z : ℤ → ℝ) (S : Finset ℤ) (r : ℝ) : Continuous (spikes z S r) := by
  unfold spikes bump
  fun_prop

theorem near_unique {a b : ℤ} (ha : |x-a| ≤ 1/8) (hb : |x-b| ≤ 1/8) : a = b := by
  have h₁ : (a:ℝ) < b+1 := by linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]
  have h₂ : (b:ℝ) < a+1 := by linarith [(abs_le.mp hb).1,(abs_le.mp ha).2]
  have : a < b+1 := by exact_mod_cast h₁
  have : b < a+1 := by exact_mod_cast h₂
  omega

theorem bad_once {i j : ℕ} (hi : Bad (width i) x) (hj : Bad (width j) x) : i = j := by
  have dec {a b : ℕ} (h : a < b) : width b ≤ width a/8 := by
    rw [div_eq_mul_one_div, width,width,← pow_succ]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  obtain ⟨k,hk,hk'⟩ := hi
  obtain ⟨l,hl,hl'⟩ := hj
  obtain rfl := near_unique (hk'.trans (width_small i)) (hl'.trans (width_small j))
  rcases lt_trichotomy i j with h|h|h
  · exact (hk.not_ge (hl'.trans (dec h))).elim
  · exact h
  · exact (hl.not_ge (hk'.trans (dec h))).elim

theorem bump_zero (hr : 0 < r) (ht : r ≤ |x|) : bump r x = 0 := by
  refine max_eq_left (le_trans (min_le_right _ _) ?_)
  rw [sub_nonpos,le_div_iff₀ hr]
  linarith

theorem spikes_eq (hz : ∀ k, k ∉ S → z k = 0) (hr : 0 < r) (hs : r ≤ 1/8)
    {k : ℤ} (hk : |x-k| ≤ r) :
    spikes z S r x = z k * bump r (x-k) := by
  refine sum_eq_single k (fun j _ hj => ?_) (fun h => by rw [hz _ h, zero_mul])
  rw [bump_zero hr (le_of_not_gt fun h => hj (near_unique (h.le.trans hs) (hk.trans hs))),mul_zero]

theorem spikes_center (hz : ∀ k, k ∉ S → z k = 0) (hr : 0 < r) (hs : r ≤ 1/8)
    {k : ℤ} (hk : |x-k| ≤ r/8) : spikes z S r x = z k := by
  have hb : 1 ≤ 2 - 2*|x-(k:ℝ)|/r := by
    rw [le_sub_comm,div_le_iff₀ hr]
    linarith
  rw [spikes_eq hz hr hs (show |x-k| ≤ r by linarith),bump,min_eq_left hb,
      max_eq_right zero_le_one,mul_one]

theorem spikes_good (hz : ∀ k, k ∉ S → z k = 0) (hr : 0 < r) (hs : r ≤ 1/8)
    (hx : ¬ Bad r x) {k : ℤ} (hk : |x-k| ≤ r) : spikes z S r x = z k :=
  spikes_center hz hr hs (le_of_not_gt fun h => hx ⟨k,h,hk⟩)

theorem spikes_near (hr : 0 < r) (hx : spikes z S r x ≠ 0) :
    ∃ k : ℤ, |x-k| ≤ r := by
  by_contra! h
  exact hx (sum_eq_zero fun k _ => by rw [bump_zero hr (h k).le,mul_zero])

theorem Sample.spikes_bound (H : Sample z B) (hz : ∀ k, k ∉ S → z k = 0)
    (hr : 0 < r) (hs : r ≤ 1/8) (t : ℝ) : |spikes z S r t| ≤ B := by
  by_cases h : spikes z S r t = 0
  · rw [h,abs_zero]; exact H.pos.le
  obtain ⟨k,hk⟩ := spikes_near hr h
  rw [spikes_eq hz hr hs hk,abs_mul,abs_of_nonneg (show 0 ≤ bump r (t-k) from le_max_left _ _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (max_le zero_le_one (min_le_left _ _))).trans (H.size _)

theorem Sample.hit (H : Sample z B) (hz : ∀ k, k ∉ S → z k = 0)
    (hr : 0 < r) (hs : r ≤ 1/8) (hx : ¬ Bad r x) (h : spikes z S r x ≠ 0) :
    ∃ j : ℤ, |x-6*j| ≤ r/8 := by
  obtain ⟨k,hk⟩ := spikes_near hr h
  rw [spikes_good hz hr hs hx hk] at h
  obtain ⟨j,rfl⟩ := H.lattice k h
  refine ⟨j,?_⟩
  have e := le_of_not_gt (fun hp => hx ⟨_,hp,hk⟩)
  push_cast at e
  exact e

theorem Sample.middle (H : Sample z B) (hz : ∀ k, k ∉ S → z k = 0)
    (hr : 0 < r) (hs : r ≤ 1/8) (hy : ¬ Bad r y)
    (hx : 0 ≤ x) (hxy : x ≤ y) (h : spikes z S r x = 0) :
    3*|spikes z S r y| ≤ B := by
  by_cases he : spikes z S r y = 0
  · rw [he,abs_zero,mul_zero]; exact H.pos.le
  obtain ⟨k,hk⟩ := spikes_near hr he
  rw [spikes_good hz hr hs hy hk]
  apply H.small k
  rintro rfl
  have he' : |x-((0:ℤ):ℝ)| ≤ r/8 := by
    have e := le_of_not_gt (fun hp => hy ⟨_,hp,hk⟩)
    simp only [Int.cast_zero,sub_zero] at *
    rw [abs_of_nonneg hx]
    exact hxy.trans ((le_abs_self y).trans e)
  rw [spikes_center hz hr hs he'] at h
  exact he ((spikes_good hz hr hs hy hk).trans h)

end Whitney.Maximum
