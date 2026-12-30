import WhitneyLean
/-!
A finite lookup table with a checked key at each slot. A collision, or
an unused slot, can only return zero. Heights are stored with offset B.
-/
namespace Whitney.Maximum

structure Table where
  B : ℕ
  p : ℕ
  q : ℕ
  offsets : ℕ
  keys : ℕ
  values : ℕ

namespace Table
variable (t : Table)

def index (x : ℕ) := (x % t.q + ((t.offsets >>> (10*(x%t.p))) % 1024)) % 1024
def key (i : ℕ) := ((t.keys >>> (36*i)) % 68719476736)
def val (i : ℕ) := ((t.values >>> (29*i)) % 536870912)
def get (x : ℕ) :=
  if Nat.beq (t.key (t.index x)) x then t.val (t.index x) else t.B
def mag (i : ℕ) := t.val i - t.B + (t.B - t.val i)
def test (a h : ℕ) : Bool :=
  let u := t.get a + 3*t.get (a+2*h)
  let v := 3*t.get (a+h) + t.get (a+3*h)
  Nat.ble u (v+t.B) && Nat.ble v (u+t.B)

/-- All six choices of the two occupied positions. A negative start is
rounded up to zero and never used by the implication proved below. -/
def six (x y : ℕ) : Bool :=
  let h := y-x
  t.test x h && t.test (x-h) h && t.test (x-2*h) h &&
    t.test x (h/2) && t.test (x-h/2) (h/2) && t.test x (h/3)

def pair (i j : ℕ) : Bool :=
  Nat.ble (3*t.mag i + 5*t.mag j) t.B || Nat.ble (t.mag i+1) (t.mag j) ||
    if Nat.ble (t.key i) (t.key j) then t.six (t.key i) (t.key j)
    else t.six (t.key j) (t.key i)

def all (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => P n && all P n

def entry (i : ℕ) : Bool :=
  Nat.beq (t.key i % 6) 0 && Nat.ble (t.mag i) t.B &&
    (Nat.beq (t.key i) 0 || Nat.ble (3*t.mag i) t.B) &&
    (Nat.ble (8*t.mag i) t.B || all (t.pair i) 1024)

def batch (k : ℕ) := all (fun j => t.entry (32*k+j)) 32

end Table
end Whitney.Maximum
