import WhitneyLean
import WhitneyWork.IntervalJet

/-! On a subdivision interval the two factors in the weight move
in opposite directions. We bound them separately at the endpoints. -/
open Set Whitney.Kryakin
namespace Whitney.Maximum.Flow.Node

variable {n k i W M E : ℕ} {a b v : ℝ}

noncomputable def density (n k W : ℕ) (v : ℝ) :=
  W*k*psi n (k/v)/v^2

theorem density_box (hn : 9 ≤ n) (hk : 0 < k) (ha : (k:ℝ) ≤ a)
    (hv : v ∈ Icc a b) (W : ℕ) :
    W*k*psi n (k/a)/b^2 ≤ density n k W v ∧
    density n k W v ≤ W*k*psi n (k/b)/a^2 := by
  have ka : (0:ℝ) < k := by exact_mod_cast hk
  have pa := ka.trans_le ha
  have pv := pa.trans_le hv.1
  have h₀ := div_le_div_of_nonneg_left ka.le pa hv.1
  have h₁ := div_le_div_of_nonneg_left ka.le pv hv.2
  have hu := (div_le_one pa).mpr ha
  have he := psi_anti hn h₀ hu
  have hh := psi_anti hn h₁ (h₀.trans hu)
  have hc : 0 ≤ (W:ℝ)*k := by positivity
  exact ⟨div_le_div₀ (mul_nonneg hc (psi_nonneg n (h₀.trans hu)))
      (mul_le_mul_of_nonneg_left he hc) (by positivity)
      (pow_le_pow_left₀ pv.le hv.2 2),
    div_le_div₀ (mul_nonneg hc (psi_nonneg n (h₁.trans (h₀.trans hu))))
      (mul_le_mul_of_nonneg_left hh hc) (by positivity)
      (pow_le_pow_left₀ pa.le hv.1 2)⟩

def goodError (n k W M i E : ℕ) :=
  let p := sampleJet n (k*64) i
  let q := sampleJet n (k*64) (i+1)
  decide (M*p.d*(i+1)^2 ≤ W*k*64^2*p.b+E*p.d*(i+1)^2 ∧
          W*k*64^2*q.b ≤ (M+E)*q.d*i^2)

noncomputable def edge (i : ℕ) : ℝ := (i:ℝ)/64

theorem error_spec (hn : 9 ≤ n) (hk : 0 < k) (hi : k*64 ≤ i)
    (h : goodError n k W M i E = true) (hv : v ∈ Icc (edge i) (edge (i+1))) :
    |density n k W v-M| ≤ E := by
  obtain ⟨lo,up⟩ := of_decide_eq_true h
  have hp : 0 < i := by omega
  have ha : (k:ℝ) ≤ edge i := (le_div_iff₀ (by norm_num : (0:ℝ)<64)).mpr (by exact_mod_cast hi)
  obtain ⟨h₀,h₁⟩ := density_box hn hk ha hv W
  have e₀ (j : ℕ) : (k:ℝ)/edge j = (↑(k*64:ℕ):ℝ)/j := by
    unfold edge
    push_cast
    ring_nf
  obtain ⟨hd,hb⟩ := sample_eq hp hi n
  obtain ⟨hd',hb'⟩ := sample_eq (Nat.succ_pos i) (hi.trans (Nat.le_succ i)) n
  rw [e₀,hb] at h₀
  rw [e₀,hb'] at h₁
  let p := sampleJet n (k*64) i
  let q := sampleJet n (k*64) (i+1)
  have hlow : (M:ℝ)*p.d*(i+1)^2 ≤ (W:ℝ)*k*64^2*p.b+(E:ℝ)*p.d*(i+1)^2 :=
    by exact_mod_cast lo
  have hupp : (W:ℝ)*k*64^2*q.b ≤ ((M:ℝ)+E)*q.d*i^2 := by exact_mod_cast up
  rw [abs_le]
  have gl : (M:ℝ)-E ≤ W*k*((p.b:ℝ)/p.d)/edge (i+1)^2 := by
    unfold edge
    rw [Nat.cast_add,Nat.cast_one]
    have hpos : 0 < (p.d:ℝ) := by exact_mod_cast hd
    field_simp
    linarith only [hlow]
  have gu : W*k*((q.b:ℝ)/q.d)/edge i^2 ≤ (M:ℝ)+E := by
    unfold edge
    have hpos : 0 < (q.d:ℝ) := by exact_mod_cast hd'
    field_simp
    linarith only [hupp]
  constructor <;> linarith only [gl.trans h₀,h₁.trans gu]

end Whitney.Maximum.Flow.Node
