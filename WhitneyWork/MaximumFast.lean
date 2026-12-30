import WhitneyLean
import WhitneyWork.MaximumBill

/-! Exact tabulation of the recurrence and rational majorants of the integral prices.
The natural numbers are merely witnesses. Each entry is checked in the kernel. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Mid
structure Input where
  den : ℕ
  width : ℕ
  coeff : ℕ
  prices : ℕ

namespace Input
def a (x : Input) (i : ℕ) : ℚ := ((x.coeff >>> (i*x.width)) % 2^x.width : ℕ) / (x.den:ℚ)
def p (x : Input) (i : ℕ) : ℚ := ((x.prices >>> (i*27)) % 134217728 : ℕ) / (100000000:ℚ)
def recurrence (x : Input) (n i : ℕ) :=
  x.a i = min 1 (((n:ℚ)/(i+1) + i*x.a (i+1))/(n-i))
instance (x : Input) (n i : ℕ) : Decidable (x.recurrence n i) := by unfold recurrence;infer_instance
def w (x : Input) (n j : ℕ) :=
  x.a (min j (n-j)) * |1/(j:ℚ) - 1/(↑((n+1)/2:ℕ):ℚ)|
def money (x : Input) (n : ℕ) :=
  ∑ i ∈ Finset.range n, x.w n (i+1) * x.p (min (i+1) (cut n+1))
def mass (x : Input) (n : ℕ) := ∑ i ∈ Finset.range n, x.w n (i+1)
def distance (x : Input) (n : ℕ) := ∑ i ∈ Finset.range n,
  (1-((i+1:ℕ):ℚ)/n)*x.a (min (i+1) (n-(i+1))) / (i+1:ℕ)
def check (x : Input) (n : ℕ) :=
  decide (x.a (n/2) = 1) &&
  (List.range (n/2)).all (fun i => decide (x.recurrence n i)) &&
  (List.range (cut n+1)).all (fun i => decide (price n (i+1) ≤ x.p (i+1))) &&
  decide (x.money n ≤ 2841/10000) &&
  decide (x.money n - x.mass n / qHar n ≤ 941/10000) &&
  decide (x.distance n ≤ 118/100) &&
  decide (522/100 ≤ qHar n) &&
  decide (qHar n ≤ 61/10)
end Input
end Mid
end Whitney.Maximum
