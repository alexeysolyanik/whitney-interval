import WhitneyLean
import WhitneyWork.MaximumGrid

/-! A violating progression has a largest entry and a second nonzero
entry. These two positions determine the whole progression. -/
namespace Whitney.Maximum.Table

variable {t : Table}

theorem all_spec {P : ℕ → Bool} {n : ℕ} (H : all P n = true) {i : ℕ} (hi : i < n) :
    P i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all,Bool.and_eq_true] at H
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · exact H.1
    · exact ih H.2 h

def valid (t : Table) := ∀ i, i < 1024 → t.entry i = true

theorem valid_of_batch (H : ∀ k, k < 32 → t.batch k = true) : t.valid := by
  intro i hi
  have he := all_spec (H (i/32) (by omega)) (i := i%32) (by omega)
  simpa only [Nat.div_add_mod] using he

def Z (t : Table) (k : ℕ) : ℤ := (t.get k:ℤ) - t.B

theorem idx_lt (t : Table) (x : ℕ) : t.index x < 1024 := Nat.mod_lt _ (by decide)
theorem key_of_ne {x : ℕ} (hx : t.Z x ≠ 0) : t.key (t.index x) = x := by
  unfold Z get at hx
  split at hx
  · exact Nat.beq_eq.mp (by assumption)
  · exact (hx (sub_self _)).elim

theorem mag_eq {x : ℕ} (hx : t.Z x ≠ 0) : t.mag (t.index x) = (t.Z x).natAbs := by
  have hk := key_of_ne hx
  unfold Z get mag
  rw [hk, show Nat.beq x x = true by simp]
  simp only [ite_true]
  omega

theorem bounds (H : t.valid) (x : ℕ) :
    (t.Z x ≠ 0 → x % 6 = 0) ∧ (t.Z x).natAbs ≤ t.B ∧
    (x ≠ 0 → 3*(t.Z x).natAbs ≤ t.B) := by
  by_cases hx : t.Z x = 0
  · simp [hx]
  have e := H _ (idx_lt t x)
  simp only [entry,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,
    key_of_ne hx,mag_eq hx] at e
  exact ⟨fun _ => e.1.1.1,e.1.1.2,fun h => e.1.2.resolve_left h⟩

theorem meet (H : t.valid) {x y : ℕ}
    (hx : 8*(t.Z x).natAbs > t.B) (hy : t.Z y ≠ 0)
    (ho : (t.Z y).natAbs ≤ (t.Z x).natAbs)
    (hxy : 3*(t.Z x).natAbs + 5*(t.Z y).natAbs > t.B) :
    t.six (min x y) (max x y) = true := by
  have hx' : t.Z x ≠ 0 := by omega
  have e := H _ (idx_lt t x)
  simp only [entry,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,mag_eq hx'] at e
  have h := all_spec (e.2.resolve_left (by omega)) (idx_lt t y)
  simp only [pair,Bool.or_eq_true,Nat.ble_eq,mag_eq hx',mag_eq hy,key_of_ne hx',key_of_ne hy,
    show ¬ (3*(t.Z x).natAbs+5*(t.Z y).natAbs ≤ t.B) by omega,
    show ¬ ((t.Z x).natAbs+1 ≤ (t.Z y).natAbs) by omega, false_or] at h
  rcases le_total x y with hle | hle
  · simpa only [min_eq_left hle,max_eq_right hle,hle,ite_true] using h
  · rcases hle.eq_or_lt with he|he
    · subst y; simpa using h
    · simpa only [min_eq_right hle,max_eq_left hle,he.not_ge,ite_false] using h

/-- Two specified terms of a progression. -/
def hit (t : Table) (x y : ℕ) : Prop :=
  t.Z x ≠ 0 ∧ t.Z y ≠ 0 ∧
  (t.B < 3*(t.Z x).natAbs + 5*(t.Z y).natAbs ∧ (t.Z y).natAbs ≤ (t.Z x).natAbs ∨
   t.B < 3*(t.Z y).natAbs + 5*(t.Z x).natAbs ∧ (t.Z x).natAbs ≤ (t.Z y).natAbs)

theorem hit.six_of (H : t.valid) {x y : ℕ} (h : t.hit x y) (ho : x ≤ y) :
    t.six x y = true := by
  rcases h with ⟨hx,hy,⟨he,h'⟩|⟨he,h'⟩⟩
  · simpa only [min_eq_left ho,max_eq_right ho] using
      meet H (x := x) (by omega) hy h' he
  · simpa only [min_eq_right ho,max_eq_left ho] using
      meet H (x := y) (by omega) hx h' he

theorem small_of_miss {x y : ℕ} (h : ¬t.hit x y) (hx : t.Z x ≠ 0)
    (ho : (t.Z y).natAbs ≤ (t.Z x).natAbs) :
    t.Z y = 0 ∨ 3*(t.Z x).natAbs + 5*(t.Z y).natAbs ≤ t.B := by
  by_cases hy : t.Z y = 0
  · exact .inl hy
  exact .inr (le_of_not_gt fun he => h ⟨hx,hy,.inl ⟨he,ho⟩⟩)

theorem hit.flip {x y : ℕ} (h : t.hit x y) : t.hit y x :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

theorem test_sound {a h : ℕ} (ht : t.test a h = true) :
    (t.Z a - 3*t.Z (a+h) + 3*t.Z (a+2*h) - t.Z (a+3*h)).natAbs ≤ t.B := by
  simp only [test,Bool.and_eq_true,Nat.ble_eq] at ht
  unfold Z
  omega

end Whitney.Maximum.Table
