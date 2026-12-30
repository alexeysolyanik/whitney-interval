import WhitneyLean
import WhitneyWork.IntervalOuter

/-! The two remaining statements are independent.  The first is a bound
on a normalized remainder.  The second concerns four prescribed values. -/
namespace Whitney.Successive.Sums
open Whitney.Maximum
variable {g : ℝ → ℝ} {A p r : ℝ}

theorem narrow (H : Contacts.Profile g A p r) (hp : p ≤ r) (he : threshold ≤ A) :
    1/1821 < p ∧ p ≤ 1/32 ∧ p ≤ r ∧ r ≤ 1/12 :=
  restrict located H hp he

def Inner : Prop := ∀ ⦃g : ℝ → ℝ⦄ ⦃A p r : ℝ⦄, Contacts.Profile g A p r →
    1/1821 < p → p ≤ 1/32 → p ≤ r → r ≤ 1/12 → A ≤ 64357/100000

theorem upper_of_inner (inner : Inner) : W 3 ≤ ENNReal.ofReal (64357/100000) := by
  apply Contacts.transfer (by norm_num)
  intro g A p r hp H
  rcases le_total A threshold with h | h
  · exact h.trans (by norm_num [threshold])
  obtain ⟨hl,hu,pr,hr⟩ := narrow H hp h
  exact inner H hl hu pr hr

theorem inner_of_rows (rows : Cover threshold 5) : Inner := by
  intro g A p r H hp hi pr hr
  rcases le_total A threshold with h | h
  · exact h.trans (by norm_num [threshold])
  obtain ⟨R,d,hβ,hL,used,cost⟩ := rows p r H.left pr (by linarith)
  have he := R.balance H h (stage_valid threshold 5) used
  rw [hβ, zero_mul, add_zero] at he
  linarith only [he,cost,mul_le_mul_of_nonneg_left h hL.le]

theorem outside_chain {n : ℕ} (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 8 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 < ENNReal.ofReal (645/1000) :=
  ⟨(separated_rounded hn hr hne).1,third_bounds⟩

theorem rounded_chain_of_local_bounds {n : ℕ}
    (cells : ∀ k : ℕ, 9 ≤ k → k ≤ 103 → FirstCell k)
    (inner : Inner) (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(separated_of_cells cells hn hne).trans (ENNReal.ofReal_le_ofReal (by norm_num)),
    Lower.lower_bound,upper_of_inner inner⟩

end Whitney.Successive.Sums

