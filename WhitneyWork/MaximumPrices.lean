import WhitneyLean
import WhitneyWork.KryakinInside

/-! A coordinate-wise estimate on the displaced grid in V7, §8. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Inner

def qBlock (k : ℕ) (u : ℚ) : ℚ :=
  ∏ i ∈ Finset.range k, (1+u/((i:ℚ)+1))

def point (n j a : ℕ) : ℚ := (↑(n-j):ℚ)*a/(8*(n+1:ℚ))

def price (n j a : ℕ) : ℚ :=
  let v := point n j (a+1)
  v * qBlock j v * qBlock (n-j) (-point n j a) * (n+1:ℚ)/n

def cap (n j : ℕ) : ℕ → ℚ
  | 0 => 0
  | a+1 => max (price n j a) (cap n j a)

def qH (n : ℕ) := ∑ i ∈ Finset.range n, 1/((i:ℚ)+1)

def cost (n i : ℕ) : ℚ :=
  1 + (∑ j ∈ Finset.range (n+1), cap n j 8 / |(j:ℚ)-i|) +
      |qH (n-i) - qH i| * cap n i 8

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem finite_cost {n i : ℕ} (hn : 9 ≤ n) (hu : n ≤ 16) (hi : 0 < i) (hj : i < n) :
    cost n i ≤ 7/25 * (Nat.choose n i:ℚ) := by
  interval_cases n <;> interval_cases i <;> decide +kernel

end Inner
end Whitney.Maximum
