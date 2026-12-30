import WhitneyLean
import WhitneyWork.MaximumSound

/-! A geometric realization of the checked mesh, with up to three
subintervals per unit. Their lengths are allowed to be zero. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum
namespace Mesh

variable {n i h k j : ℕ} {f : ℝ → ℝ} {T : ℝ} {g : Mesh} {z V : ℕ → ℝ}

def nodeAt (m : ℕ) (u v : ℝ) (i : ℕ) : ℝ :=
  ((i/m:ℕ):ℝ) + if i%m = 0 then 0 else if i%m = 1 then u else v

def data (f _z : ℕ → ℝ) (u v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => u
  | 2 => v-u
  | 3 => 1-v
  | i+4 => f i

variable {m : ℕ} {u v : ℝ}

theorem shift_at (hm : 0 < m) (i j : ℕ) :
    nodeAt m u v (i+m*j) = nodeAt m u v i + j := by
  rw [nodeAt,nodeAt,Nat.add_mul_div_left _ _ hm,Nat.add_mul_mod_self_left,Nat.cast_add]
  ring

theorem node_at (hm : 0 < m) (i : ℕ) {j : ℕ} (hj : j < m) :
    nodeAt m u v (m*i+j) = i + if j = 0 then 0 else if j = 1 then u else v := by
  rw [nodeAt,Nat.mul_add_div hm,Nat.mul_add_mod,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,
    add_zero]

theorem gap_at (hm : 0 < m) (hm' : m ≤ 3) (hu : m = 1 → u = 1) (hv : m ≤ 2 → v = 1)
    (F : ℕ → ℝ) (i : ℕ) :
    nodeAt m u v (i+1)-nodeAt m u v i = data F z u v (1+i%m) := by
  have E (l j : ℕ) (he : j < m) :
      nodeAt m u v (m*l+j+1)-nodeAt m u v (m*l+j) = data F z u v (1+j) := by
    rw [add_assoc,add_comm (m*l),add_comm (m*l),shift_at hm,shift_at hm]
    interval_cases m <;> interval_cases j <;> norm_num [nodeAt,data] at * <;> linarith
  simpa only [Nat.div_add_mod] using E (i/m) (i%m) (Nat.mod_lt i hm)

theorem impossible (hc : g.Verified n) (hn : n ≤ 8) (H : Signal n f T)
    (huv : 0 ≤ u) (hv : u ≤ v) (hv' : v ≤ 1) (he : g.m = 1 → u = 1)
    (he' : g.m ≤ 2 → v = 1)
    (ht : nodeAt g.m u v g.top ≤ T)
    (ha : f (nodeAt g.m u v g.a) = 1) (hb : f (nodeAt g.m u v g.b) = -1)
    (h₁ : g.c ≤ g.top → f (nodeAt g.m u v g.c) = 1)
    (h₂ : g.d ≤ g.top → f (nodeAt g.m u v g.d) = -1) : False := by
  have sz : 1 ≤ g.m ∧ g.m ≤ 3 ∧ g.top ≤ 1020 := by
    obtain ⟨a,b,c,d,rows,h⟩ := hc
    simp only [check,Bool.and_eq_true,Nat.ble_eq] at h
    exact ⟨h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2⟩
  let z := nodeAt g.m u v
  let F (i : ℕ) := Kryakin.prim f (z i)
  let V := data F z u v
  have gap (i : ℕ) : z (i+1)-z i = V (1+i%g.m) := gap_at sz.1 sz.2.1 he he' F i
  have mon : Monotone z := by
    apply monotone_nat_of_le_succ
    intro i
    rw [← sub_nonneg,gap]
    have := (Nat.mod_lt i sz.1).trans_le sz.2.1
    generalize i%g.m = j at *
    interval_cases j <;> norm_num [V,data] <;> linarith
  have henv : Env g n f T z V := by
    refine ⟨H,hn,sz.1,sz.2.1,sz.2.2,?_,?_,shift_at sz.1,rfl,?_,gap,fun i => rfl⟩
    · intro i hi
      have h0 : z 0 = 0 := by simp [z,nodeAt]
      exact ⟨h0 ▸ mon (Nat.zero_le i), (mon hi).trans ht⟩
    · intro i hi hh
      unfold atPoint
      split
      · next h =>
        simp only [plus,Bool.or_eq_true,Nat.beq_eq] at h
        rw [Int.cast_one]
        rcases h with rfl|rfl
        · exact ha
        · exact h₁ hi
      · next h =>
        have hm := (Bool.or_eq_true _ _ |>.mp hh).resolve_left h
        simp only [minus,Bool.or_eq_true,Nat.beq_eq] at hm
        rw [Int.cast_neg,Int.cast_one]
        rcases hm with rfl|rfl
        · exact hb
        · exact h₂ hi
    · exact ⟨huv,sub_nonneg.mpr hv,sub_nonneg.mpr hv',show u+(v-u)+(1-v)=1 by ring⟩
  exact henv.exclude hc

end Mesh
end Whitney.Maximum
