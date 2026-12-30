import WhitneyLean
import WhitneyWork.KryakinPacked
import WhitneyWork.KryakinWeights

/-! Rational data for the remaining scale estimates.
Positive variation is needed only up to the midpoint. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Mid

def scale16 : List ℕ → ℕ
  | [] => 1
  | j::l => (16*j)*scale16 l

def pack16 (a b X : ℕ) : List ℕ → ℕ
  | [] => 1
  | j::l => ((16*j-a)+(16*j-b)*X)*pack16 a b X l

def base16 (l : List ℕ) := 2^(13*l.length+1)

def quick (a b : ℕ) (l : List ℕ) (i : ℕ) : ℚ :=
  let X := base16 l
  if i ≤ l.length then
    let u := pack16 a b X l >>> ((13*l.length+1)*i)
    ((u % X : ℕ) : ℚ) / scale16 l
  else qProduct ((a:ℚ)/16) (((b:ℚ)-a)/16) l i

def bill (d : ℕ) (p : ℕ → ℚ) (a h : ℚ) :=
  h * qPositive d (fun i => 2*p i + qLinear (d-1) (qDiff (d-1) p) (a/h) ((a+h)/h) i)

def subtotal (a b : ℕ) (l : List ℕ) :=
  bill l.length (quick a b l) ((a:ℚ)/16) (((b:ℚ)-a)/16)

def area (n : ℕ) (l : List ℕ) :=
  if n = 104 then subtotal 0 5 l + subtotal 5 6 l + subtotal 6 7 l + subtotal 7 8 l
  else bill l.length (fastCoeff 0 1 l) 0 (1/2)

def cut (n : ℕ) : ℕ :=
  if n ≤ 104 then 32 else if n ≤ 105 then 15 else if n ≤ 106 then 10 else
  if n ≤ 108 then 7 else if n ≤ 110 then 5 else if n ≤ 114 then 4 else
  if n ≤ 129 then 3 else 2

def price (n j : ℕ) : ℚ :=
  let l := gapIndices n (min j (cut n))
  2*area n l - fastArea (if j ≤ cut n then l else mainIndices n)

def qAlpha (n j : ℕ) :=
  let i := min j (n-j)
  qLeftWeight n i (n/2-i)

def qCharge (n j : ℕ) := (1-(j:ℚ)/n)*qAlpha n j / j
def bank (n : ℕ) := ∑ i ∈ Finset.range n, qWeight n (i+1)
def total (n : ℕ) := ∑ i ∈ Finset.range n, qWeight n (i+1)*price n (i+1)
def toll (n : ℕ) := ∑ i ∈ Finset.range n, qCharge n (i+1)
def qHar (n : ℕ) := ∑ i ∈ Finset.range n, 1/((i:ℚ)+1)

def test (n : ℕ) :=
  decide (total n ≤ 2841/10000) &&
  decide (total n - bank n / qHar n ≤ 941/10000) &&
  decide (toll n ≤ 118/100) &&
  decide (522/100 ≤ qHar n) &&
  decide (qHar n ≤ 61/10) &&
  decide (1 ≤ cut n) && decide (cut n < middle n)

end Mid
end Whitney.Maximum
