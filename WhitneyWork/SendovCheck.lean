import WhitneyLean

/-!
Integer sums of third differences at a maximum of the interpolation error.
This approach uses the three zeros of the error. Each argument has a label below 4096. Its two coordinates
are the numerators at the ends of the interval, each in a 56-bit field.
A row contains four 12-bit labels followed by a nonnegative weight.
Negative multipliers are handled by reversing the progression. A final
label 4095 denotes a single residual term, its second field giving the sign.
The two sides of the identity are packed separately in radix 2^80.
The meaning of a successful check is proved in SendovPeak.
-/

namespace Whitney.Sendov

structure Grid where
  den : ℕ
  table : ℕ

def Grid.atIdx (g : Grid) (i : ℕ) := (g.table >>> (56*i)) % 72057594037927936

def Grid.nodes (g : Grid) (q : ℕ) : Bool :=
  Nat.ble 1 g.den && Nat.beq (g.atIdx 0) 0 && Nat.beq (2*g.atIdx 1) g.den &&
  Nat.beq (g.atIdx 2) g.den &&
  (if q = 0 then Nat.beq (g.atIdx 3) 0 else Nat.beq (g.atIdx 3 * q) g.den)

def Grid.fits (g : Grid) (a b c d : ℕ) : Bool :=
  Nat.ble (g.atIdx a) g.den &&
    (if d = 4095 then true else
      Nat.ble (g.atIdx d) g.den &&
      Nat.beq (g.atIdx a + g.atIdx c) (2 * g.atIdx b) &&
      Nat.beq (g.atIdx b + g.atIdx d) (2 * g.atIdx c))

def idx (r k : ℕ) := (r >>> (12*k)) % 4096
def weight (r : ℕ) := r >>> 48
def lane (i w : ℕ) := w <<< (80*i)

def fits (l r : Grid) (z : ℕ) : Bool :=
  l.fits (idx z 0) (idx z 1) (idx z 2) (idx z 3) &&
  r.fits (idx z 0) (idx z 1) (idx z 2) (idx z 3)

def plus (z : ℕ) :=
  if idx z 3 = 4095 then
    if idx z 1 = 0 then lane (idx z 0) (weight z) else 0
  else lane (idx z 0) (weight z) + lane (idx z 2) (3*weight z)

def minus (z : ℕ) :=
  if idx z 3 = 4095 then
    if idx z 1 = 0 then 0 else lane (idx z 0) (weight z)
  else lane (idx z 1) (3*weight z) + lane (idx z 3) (weight z)

/-- Single values at the three interpolation nodes are free. All other
single values cost the (unknown) maximum of the interpolation error. -/
def steps (z : ℕ) := if idx z 3 = 4095 then 0 else weight z
def rest (z : ℕ) :=
  if idx z 3 = 4095 then (if idx z 0 < 3 then 0 else weight z) else 0

def total (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | z :: zs => f z + total f zs

/-- Label 3 is the maximum point. If its coefficient is S and the residual
mass is R we must have S > R and den * cost ≤ num * (S - R). -/
def check (q p num den S : ℕ) (l r : Grid) (zs : List ℕ) : Bool :=
  l.nodes q && r.nodes p && zs.all (fits l r) &&
  Nat.beq (total plus zs) (total minus zs + lane 3 S) &&
  Nat.ble (4 * total weight zs + S + 1) (2^80) &&
  Nat.ble (total rest zs + 1) S &&
  Nat.ble (den * total steps zs) (num * (S - total rest zs))

def Checked (q p num den : ℕ) : Prop :=
  ∃ S l r zs, check q p num den S l r zs = true

/-- Concatenation of blocks of 128-bit rows. -/
def block : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, tail => tail
  | n+1, x, tail => x % (2^128) :: block n (x >>> 128) tail

end Whitney.Sendov
