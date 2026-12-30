import WhitneyLean
import WhitneyWork.SendovCheck

/-! V7, §1. The grid consists of m cells per unit interval. The
first four labels stand for 1 and three lengths. Labels 4+i
stand for values of the primitive, including its value at zero. -/
namespace Whitney.Maximum

structure Mesh where
  m : ℕ
  top : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def readRows : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, tail => tail
  | n+1, x, tail => x % (2^80) :: readRows n (x >>> 80) tail

namespace Mesh

def plus (g : Mesh) (i : ℕ) := Nat.beq i g.a || Nat.beq i g.c
def minus (g : Mesh) (i : ℕ) := Nat.beq i g.b || Nat.beq i g.d
def atPoint (g : Mesh) (i : ℕ) : ℤ := if g.plus i then 1 else -1

/-- An elementary row. The four fields have lengths 10, 10, 4 and 1.
The remainder of the word gives the absolute weight. -/
def site (w : ℕ) := w % 1024
def dist (w : ℕ) := (w >>> 10) % 1024
def pivot (w : ℕ) := (w >>> 20) % 16
def mass (w : ℕ) := w >>> 25
def coeff (w : ℕ) : ℤ := if (w >>> 24) % 2 = 0 then mass w else -(mass w : ℤ)

def unit (i : ℕ) : ℤ := ((1:ℕ) <<< (80*i) : ℕ)
def inc (u v : ℕ) : ℤ := unit (v+4) - unit (u+4)
def len (g : Mesh) (i : ℕ) := unit (1+i%g.m)
def bin (n j : ℕ) : ℤ := (-1)^j * n.choose j

def isum (p : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => isum p k + p k

def valid (g : Mesh) (n i h k : ℕ) : Bool :=
  if h = 0 then Nat.ble (i+1) g.top
  else if k = 15 then Nat.ble (i+n*(g.m*h)+1) g.top
  else (g.plus i || g.minus i) && Nat.ble k n && Nat.ble (k*(g.m*h)) i &&
    Nat.ble (i+(n-k)*(g.m*h)) g.top

def moving (g : Mesh) (i h k j : ℕ) := i+j*(g.m*h)-k*(g.m*h)
def term (g : Mesh) (i h k j : ℕ) : ℤ :=
  if k = 15 then inc (i+j*(g.m*h)) (i+j*(g.m*h)+1)
  else if j = k then g.atPoint i * unit 0
  else inc (g.moving i (h-1) k j) (g.moving i h k j)

def fac (k j : ℕ) : ℤ :=
  if k = 15 ∨ j = k then 840 else 840/((j:ℤ)-k)

def column (g : Mesh) (n i h k j : ℕ) : ℤ :=
  bin n j * fac k j * g.term i h k j

def dual (g : Mesh) (n w : ℕ) : ℤ :=
  let i := site w
  let h := dist w
  let k := pivot w
  if h = 0 then coeff w * inc i (i+1) - (mass w:ℤ)*g.len i
  else coeff w * (500 * isum (g.column n i h k) (n+1)) -
    (mass w:ℤ) * (779*840 * (if k = 15 then g.len i else unit 0))

def total (f : ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | z :: zs => f z + total f zs

def balance (_g : Mesh) (a b c d : ℕ) : ℤ :=
  ((a:ℤ)+1)*unit 0 + (b:ℤ)*unit 1 + (c:ℤ)*unit 2 + (d:ℤ)*unit 3 -
    ((a:ℤ)+1)*(unit 1+unit 2+unit 3)

def cost (w : ℕ) := mass w * (if dist w = 0 then 3 else 2^32)

def check (g : Mesh) (n a b c d : ℕ) (rows : List ℕ) : Bool :=
  Nat.ble 1 b && Nat.ble 1 c && Nat.ble 1 d &&
  Nat.ble 1 g.m && Nat.ble g.m 3 && Nat.ble g.top 1020 &&
  rows.all (fun w => g.valid n (site w) (dist w) (pivot w)) &&
  Nat.ble (Sendov.total cost rows + (4*(a+1)+b+c+d)+1) (2^80) &&
  decide (total (g.dual n) rows = g.balance a b c d)

def Verified (g : Mesh) (n : ℕ) : Prop :=
  ∃ a b c d rows, g.check n a b c d rows = true

end Mesh
end Whitney.Maximum
