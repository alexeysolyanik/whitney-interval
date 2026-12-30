import WhitneyLean
import WhitneyWork.IntervalShort22
import WhitneyWork.IntervalOrder23
import WhitneyWork.IntervalOrder24
import WhitneyWork.IntervalOrder25
import WhitneyWork.IntervalOrder26
import WhitneyWork.IntervalOrder27
import WhitneyWork.IntervalOrder28

/-! The interval bound directly from integrated differences and a short
partition of the first unit interval. The fixed two-grid data are not
used for the additional orders. -/
namespace Whitney.Maximum.Flow.Short
open Whitney.Successive.Sums.Rounded
variable {n : ℕ}

theorem cells28 (hl : 23 ≤ n) (hu : n ≤ 28) : FirstCell n := by
  interval_cases n
  · exact Order23.cell
  · exact Order24.cell
  · exact Order25.cell
  · exact Order26.cell
  · exact Order27.cell
  · exact Order28.cell

theorem bound28 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 28 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (642124/1000000) := by
  by_cases h : n ≤ 22 ∨ 104 ≤ n
  · exact bound22 hn hne h
  · exact upper_of_firstCell (by omega) (cells28 (by omega) (by omega))

theorem comparison28 (hn : 0 < n) (hne : n ≠ 3) (hr : n ≤ 28 ∨ 104 ≤ n) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) :=
  ⟨(bound28 hn hne hr).trans (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

theorem withChecks28
    (hi : ∀ k : ℕ, 29 ≤ k → k ≤ 103 → Fixed.integrals k)
    (ht : ∀ k : ℕ, 29 ≤ k → k ≤ 103 → Fixed.arithmetic k = true)
    (hn : 0 < n) (hne : n ≠ 3) :
    W n ≤ ENNReal.ofReal (64256/100000) ∧ ENNReal.ofReal (64256/100000) < W 3 ∧
    W 3 ≤ ENNReal.ofReal (64357/100000) := by
  by_cases h : n ≤ 28 ∨ 104 ≤ n
  · exact comparison28 hn hne h
  · have hl : 29 ≤ n := by omega
    have hu : n ≤ 103 := by omega
    exact ⟨(Fixed.one_order (by omega) (hi n hl hu) (ht n hl hu)).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)), third_rounded⟩

end Whitney.Maximum.Flow.Short
