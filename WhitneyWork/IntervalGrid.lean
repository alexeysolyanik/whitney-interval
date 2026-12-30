import WhitneyLean
import WhitneyWork.MaximumCheck

/-! A finite sequence in decreasing order of absolute value. The
auxiliary index may be any function. A lookup returns zero unless
the key stored at that index is the requested key. -/
namespace Whitney.Maximum.Lower
structure Data where
  B : ℕ
  N : ℕ
  raw : ℕ → ℕ
  idx : ℕ → ℕ
  stop : ℕ → ℕ

namespace Data
variable (t : Data)

def key (i : ℕ) := (t.raw i) >>> 48
def val (i : ℕ) := t.raw i % 281474976710656
def get (x : ℕ) :=
  let i := t.idx x
  if Nat.ble (i+1) t.N && Nat.beq (t.key i) x then t.val i else t.B
def mag (i : ℕ) := t.val i - t.B + (t.B - t.val i)
def test (a h : ℕ) : Bool :=
  let u := t.get a + 3*t.get (a+2*h)
  let v := 3*t.get (a+h) + t.get (a+3*h)
  Nat.ble u (v+t.B) && Nat.ble v (u+t.B)

def six (x y : ℕ) : Bool :=
  let h := y-x
  t.test x h && t.test (x-h) h && t.test (x-2*h) h &&
    t.test x (h/2) && t.test (x-h/2) (h/2) && t.test x (h/3)

def pair (i j : ℕ) : Bool :=
  Bool.rec (t.six (t.key j) (t.key i)) (t.six (t.key i) (t.key j))
    (Nat.ble (t.key i) (t.key j))

def sane (i : ℕ) : Bool :=
  Nat.beq (t.key i % 6) 0 && Nat.ble (t.mag i) t.B &&
    (Nat.beq (t.key i) 0 || Nat.ble (3*t.mag i) t.B) &&
    (Nat.ble t.N (i+1) || Nat.ble (t.mag (i+1)) (t.mag i)) &&
    (Nat.ble (8*t.mag i) t.B || Nat.ble t.N (t.stop i) ||
      Nat.ble (3*t.mag i + 5*t.mag (t.stop i)) t.B)

/-- A batch beginning at j in row i. -/
def batch (i j len : ℕ) := Table.all (fun k => t.pair i (j+k)) len

def Span (P : ℕ → Prop) (a b : ℕ) := ∀ i, a ≤ i → i < b → P i

theorem Span.join {P : ℕ → Prop} {a b c : ℕ}
    (h : Span P a b) (k : Span P b c) : Span P a c := by
  intro i hi hj
  rcases lt_or_ge i b with u | u
  · exact h i hi u
  · exact k i u hj

theorem Span.one {P : ℕ → Prop} {i : ℕ} (h : P i) : Span P i (i+1) := by
  intro j hj hk
  rwa [show j = i by omega]

def Cover (i : ℕ) := Span (fun j => t.pair i j = true) i (t.stop i)
def ordered (a b : ℕ) := Span (fun i => t.sane i = true) a b

theorem saneBatch (a n : ℕ)
    (h : Table.all (fun k => t.sane (a+k)) n = true) : t.ordered a (a+n) := by
  intro i hi hj
  have hh := Table.all_spec h (i := i-a) (by omega)
  rwa [show a+(i-a)=i by omega] at hh

def region (i a b : ℕ) := Span (fun j => t.pair i j = true) a b

theorem interval (i j n : ℕ) (h : t.batch i j n = true) : t.region i j (j+n) := by
  intro k hk he
  have hh := Table.all_spec h (i := k-j) (by omega)
  rwa [show j+(k-j)=k by omega] at hh

theorem toCover (i b : ℕ) (h : t.region i i b) (e : t.stop i = b) : t.Cover i := by
  unfold Cover
  rw [e]
  exact h

def valid : Prop :=
  t.ordered 0 t.N ∧ ∃ k, k < t.N ∧ 8*t.mag k ≤ t.B ∧ Span t.Cover 0 k

end Data
end Whitney.Maximum.Lower

