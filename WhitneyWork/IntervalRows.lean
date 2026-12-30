import WhitneyLean
import WhitneyWork.IntervalNearRow

/-! Propagating the right limits. An improved estimate at a node is
available on the part to its left. No estimate to its right uses it. -/
open Set Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

open Shift
variable {n : ℕ} {a b t u v l d c r s : ℝ} {e : ℕ → ℝ}

theorem Loss.monotone_tail (he : Loss n a b e) (hn : 9 ≤ n) (hab : a < b)
    (hb : b ≤ 1) (hs : RSite n b r) (ht : t ∈ Icc a b) (hp : 0 < t)
    (hc : r+curve n a b e t ≤ c) (next : tailAt n b c) : tailAt n t c := by
  intro x hx
  rcases le_total b x with h|h
  · exact next x ⟨h,hx.2⟩
  · exact tail_remainder hs (hp.trans_le hx.1) h hb
      ((add_le_add_right (he.bound hn hab ht) _).trans hc) hx.1

theorem tail_final (hn : 9 ≤ n) (hc : Kryakin.alpha n 1 / n ≤ c) :
    tailAt n 1 c := by
  intro x hx f H
  rw [le_antisymm hx.2 hx.1]
  exact ((initial (by omega : 3 ≤ n)) _ H).trans hc

theorem beyond (ht : 1 < t) (n : ℕ) (c : ℝ) : tailAt n t c := by
  intro x hx
  exact False.elim (ht.not_ge (hx.1.trans hx.2))

theorem Loss.left_node (he : Loss n a b e) (hn : 9 ≤ n) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1) (hs : Site n b r) (hc : r+curve n a b e a ≤ c) : Site n a c := by
  intro f H
  exact (he.site hn hab hb hs ⟨le_rfl,hab.le⟩ ha f H).trans (add_le_add_right hc _)

theorem Loss.right_node (he : Loss n a b e) (hn : 9 ≤ n) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1) (hs : RSite n b r) (hc : r+curve n a b e a ≤ c) : RSite n a c := by
  exact fun f H => (he.tail hn hab hb hs ⟨le_rfl,hab.le⟩ ha f H).trans hc

def Rows (n : ℕ) (v a b : ℝ) :=
  ∀ t ∈ Icc a b, ∃ l d u : ℝ, t ∈ Icc l d ∧ Band n v l d u

theorem rows_one (H : Band n v l d u) : Rows n v l d :=
  fun _ ht => ⟨l,d,u,ht,H⟩

theorem rows_join (h₁ : Rows n v a s) (h₂ : Rows n v s b) : Rows n v a b := by
  intro t ht
  rcases le_total t s with h|h
  · exact h₁ t ⟨ht.1,h⟩
  · exact h₂ t ⟨h,ht.2⟩

theorem by_rows (hn : 9 ≤ n) (hv : 0 < v) (hv' : v ≤ 1/2)
    (he : v*totalPole (support n) v ≤ 1) (hc : tailAt n v c)
    (hcost : 2*phi n v+2*c ≤ cap) (rows : Rows n v 0 1) :
    FirstCell n :=
  first_of_tables hn ⟨v,c,hv,hv',he,hc,hcost,fun x hx => rows x ⟨hx.1.le,hx.2⟩⟩

end Whitney.Maximum.Flow
