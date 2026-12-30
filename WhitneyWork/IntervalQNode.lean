import WhitneyLean
import WhitneyWork.IntervalQNear

/-! All numerical inequalities in the backward recursion are checked in ℚ. -/
open Set Whitney.Kryakin
namespace Whitney.Maximum.Flow.Q
open Shift
variable {n : ℕ} {a b u c r p s t : ℚ} {e : ℕ → ℚ}

theorem init (hn : 9 ≤ n) (h : alpha n 1 / (n:ℚ) ≤ c) :
    RSite n ((1:ℚ):ℝ) c ∧ Site n ((1:ℚ):ℝ) c ∧ tailAt n ((1:ℚ):ℝ) c := by
  rw [Rat.cast_one]
  have hr := qInitial hn h
  refine ⟨hr,site_of_remainder (by omega) zero_lt_one le_rfl hr,?_⟩
  intro x hx
  rwa [le_antisymm hx.2 hx.1]

theorem toSite (hn : 9 ≤ n) (h : 0 < a ∧ a ≤ 1) (hr : RSite n a c) :
    Site n a c := by
  have hp : (0:ℝ)<a ∧ (a:ℝ) ≤ 1 := by exact_mod_cast h
  exact site_of_remainder (by omega) hp.1 hp.2 hr

theorem nodeR (hn : 9 ≤ n) (loss : Loss n a b (fun i => (e i:ℝ)))
    (hr : RSite n b r) (h : 0 < a ∧ a < b ∧ b ≤ 1 ∧ r+e 0 ≤ c) :
    RSite n a c := by
  have hp : (0:ℝ)<a ∧ (a:ℝ)<b ∧ (b:ℝ) ≤ 1 ∧ (r:ℝ)+(e 0:ℝ) ≤ c := by exact_mod_cast h
  exact loss.right_node hn hp.1 hp.2.1 hp.2.2.1 hr (by rw [qleft]; exact hp.2.2.2)

theorem nodeP (hn : 9 ≤ n) (loss : Loss n a b (fun i => (e i:ℝ)))
    (hr : Site n b r) (h : 0 < a ∧ a < b ∧ b ≤ 1 ∧ r+e 0 ≤ c) :
    Site n a c := by
  have hp : (0:ℝ)<a ∧ (a:ℝ)<b ∧ (b:ℝ) ≤ 1 ∧ (r:ℝ)+(e 0:ℝ) ≤ c := by exact_mod_cast h
  exact loss.left_node hn hp.1 hp.2.1 hp.2.2.1 hr (by rw [qleft]; exact hp.2.2.2)

theorem nodeT (hn : 9 ≤ n) (loss : Loss n a b (fun i => (e i:ℝ)))
    (hr : RSite n b r) (ht : tailAt n b t)
    (h : 0 < a ∧ a < b ∧ b ≤ 1 ∧ r+e 0 ≤ c ∧ t ≤ c) : tailAt n a c := by
  have hp : (0:ℝ)<a ∧ (a:ℝ)<b ∧ (b:ℝ) ≤ 1 ∧ (r:ℝ)+(e 0:ℝ) ≤ c ∧ (t:ℝ) ≤ c := by
    exact_mod_cast h
  refine loss.monotone_tail hn hp.2.1 hp.2.2.1 hr ⟨le_rfl,hp.2.1.le⟩ hp.1
    (by rw [qleft];exact hp.2.2.2.1) ?_
  exact fun x hx f H => (ht x hx f H).trans hp.2.2.2.2

end Whitney.Maximum.Flow.Q
