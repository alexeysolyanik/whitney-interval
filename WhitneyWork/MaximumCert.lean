import WhitneyLean
import WhitneyWork.MaximumCheck
import WhitneyWork.MaximumSmooth

namespace Whitney.Maximum.Table

variable {t : Table}

theorem middle_miss {x y u v : ℕ} (h : 3*(t.Z x).natAbs ≤ t.B)
    (hy : ¬t.hit x y) (hu : ¬t.hit x u) (hv : ¬t.hit x v)
    (ey : (t.Z y).natAbs ≤ (t.Z x).natAbs)
    (eu : (t.Z u).natAbs ≤ (t.Z x).natAbs)
    (ev : (t.Z v).natAbs ≤ (t.Z x).natAbs) :
    3*(t.Z x).natAbs + 3*(t.Z y).natAbs + (t.Z u).natAbs + (t.Z v).natAbs ≤ t.B := by
  by_cases hx : t.Z x = 0
  · omega
  have bound {w : ℕ} (hw : ¬t.hit x w) (ew : (t.Z w).natAbs ≤ (t.Z x).natAbs) :
      3*(t.Z x).natAbs + 5*(t.Z w).natAbs ≤ t.B := by
    rcases small_of_miss hw hx ew with hz|hh
    · omega
    · exact hh
  have := bound hy ey
  have := bound hu eu
  have := bound hv ev
  omega

theorem outer_miss {x y u v : ℕ} (h : (t.Z x).natAbs ≤ t.B)
    (hy : ¬t.hit x y) (hu : ¬t.hit x u) (hv : ¬t.hit x v)
    (ey : (t.Z y).natAbs ≤ (t.Z x).natAbs)
    (eu : (t.Z u).natAbs ≤ (t.Z x).natAbs)
    (ev : (t.Z v).natAbs ≤ (t.Z x).natAbs) :
    (t.Z x).natAbs + 3*(t.Z y).natAbs + 3*(t.Z u).natAbs + (t.Z v).natAbs ≤ t.B := by
  by_cases hx : t.Z x = 0
  · omega
  have bound {w : ℕ} (hw : ¬t.hit x w) (ew : (t.Z w).natAbs ≤ (t.Z x).natAbs) :
      (t.Z x).natAbs + 7*(t.Z w).natAbs ≤ t.B := by
    rcases small_of_miss hw hx ew with hz|hh <;> omega
  have := bound hy ey
  have := bound hu eu
  have := bound hv ev
  omega

theorem max_four (x y u v : ℕ) :
    (y ≤ x ∧ u ≤ x ∧ v ≤ x) ∨ (x ≤ y ∧ u ≤ y ∧ v ≤ y) ∨
    (x ≤ u ∧ y ≤ u ∧ v ≤ u) ∨ (x ≤ v ∧ y ≤ v ∧ u ≤ v) := by omega

theorem no_pair (H : t.valid) {a b c d : ℕ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : ¬ t.hit a b) (hac : ¬ t.hit a c) (had : ¬ t.hit a d)
    (hbc : ¬ t.hit b c) (hbd : ¬ t.hit b d) (hcd : ¬ t.hit c d) :
    (t.Z a - 3*t.Z b + 3*t.Z c - t.Z d).natAbs ≤ t.B := by
  have hm : (t.Z a).natAbs + 3*(t.Z b).natAbs + 3*(t.Z c).natAbs + (t.Z d).natAbs ≤ t.B := by
    rcases max_four (t.Z a).natAbs (t.Z b).natAbs (t.Z c).natAbs (t.Z d).natAbs with
      ⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩
    · exact outer_miss (bounds H _).2.1 hab hac had e f g
    · have := middle_miss ((bounds H _).2.2 hb) hbc (mt hit.flip hab) hbd f e g
      omega
    · have := middle_miss ((bounds H _).2.2 hc) (mt hit.flip hbc) (mt hit.flip hac) hcd f e g
      omega
    · have := outer_miss (bounds H _).2.1 (mt hit.flip hbd) (mt hit.flip hcd) (mt hit.flip had) f g e
      omega
  omega

theorem step (H : t.valid) (a h : ℕ) :
    (t.Z a - 3*t.Z (a+h) + 3*t.Z (a+2*h) - t.Z (a+3*h)).natAbs ≤ t.B := by
  by_cases hh : h = 0
  · subst h; simp
  by_cases hab : t.hit a (a+h)
  · have hs := hit.six_of H hab (by omega)
    simp only [six,Bool.and_eq_true] at hs
    have ht := hs.1.1.1.1.1
    rw [show (a+h)-a = h by omega] at ht
    exact test_sound ht
  by_cases hbc : t.hit (a+h) (a+2*h)
  · have hs := hit.six_of H hbc (by omega)
    simp only [six,Bool.and_eq_true] at hs
    have ht := hs.1.1.1.1.2
    rw [show (a+2*h)-(a+h) = h by omega,show (a+h)-h = a by omega] at ht
    exact test_sound ht
  by_cases hcd : t.hit (a+2*h) (a+3*h)
  · have hs := hit.six_of H hcd (by omega)
    simp only [six,Bool.and_eq_true] at hs
    have ht := hs.1.1.1.2
    rw [show (a+3*h)-(a+2*h) = h by omega,show (a+2*h)-2*h = a by omega] at ht
    exact test_sound ht
  by_cases hac : t.hit a (a+2*h)
  · have hs := hit.six_of H hac (by omega)
    simp only [six,Bool.and_eq_true] at hs
    have ht := hs.1.1.2
    rw [show ((a+2*h)-a)/2 = h by omega] at ht
    exact test_sound ht
  by_cases hbd : t.hit (a+h) (a+3*h)
  · have hs := hit.six_of H hbd (by omega)
    simp only [six,Bool.and_eq_true] at hs
    have ht := hs.1.2
    rw [show ((a+3*h)-(a+h))/2 = h by omega,show (a+h)-h = a by omega] at ht
    exact test_sound ht
  by_cases had : t.hit a (a+3*h)
  · have hs := hit.six_of H had (by omega)
    simp only [six,Bool.and_eq_true] at hs
    have ht := hs.2
    rw [show ((a+3*h)-a)/3 = h by omega] at ht
    exact test_sound ht
  exact no_pair H (by omega) (by omega) hab hac had hbc hbd hcd

noncomputable def sample (t : Table) (k : ℤ) := if k < 0 then (0:ℝ) else (t.Z k.toNat:ℝ)

theorem sample_eq {k : ℤ} (h : 0 ≤ k) : t.sample k = (t.Z k.toNat:ℝ) := by
  simp [sample,h.not_gt]

theorem make_sample (H : t.valid) (h : 0 < t.B) : Sample t.sample (t.B:ℝ) := by
  have mem {k : ℤ} (hk : t.sample k ≠ 0) :
      0 ≤ k ∧ t.Z k.toNat ≠ 0 := by
    by_cases h0 : k < 0
    · simp [sample,h0] at hk
    · simp [sample,h0] at hk
      exact ⟨le_of_not_gt h0,hk⟩
  have hp : (0:ℝ) < t.B := by exact_mod_cast h
  refine ⟨hp,?_,?_,?_,?_,?_⟩
  · refine ⟨(Finset.range 1024).image (fun j => (t.key j:ℤ)), ?_⟩
    intro k hk
    by_contra he
    have ⟨h0,hk'⟩ := mem he
    exact hk (Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (idx_lt t k.toNat),
      by rw [key_of_ne hk',Int.toNat_of_nonneg h0]⟩)
  · intro k hk
    have ⟨h0,hk'⟩ := mem hk
    have hc := (bounds H _).1 hk'
    exact ⟨(k.toNat/6:ℕ),by omega⟩
  · intro k
    by_cases he : t.sample k = 0
    · rw [he,abs_zero]; exact hp.le
    rw [sample_eq (mem he).1,← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast (bounds H k.toNat).2.1
  · intro k hne
    by_cases he : t.sample k = 0
    · rw [he,abs_zero,mul_zero]; exact hp.le
    have h0 := (mem he).1
    rw [sample_eq h0,← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast (bounds H k.toNat).2.2 (by omega)
  · intro a h ha hh
    rw [sample_eq ha,sample_eq (by omega : 0 ≤ a+h),sample_eq (by omega : 0 ≤ a+2*h),
      sample_eq (by omega : 0 ≤ a+3*h),
      show (a+h).toNat = a.toNat+h.toNat by omega,show (a+2*h).toNat = a.toNat+2*h.toNat by omega,
      show (a+3*h).toNat = a.toNat+3*h.toNat by omega]
    have hl := Nat.cast_le (α := ℤ) |>.mpr (step H a.toNat h.toNat)
    rw [Int.natCast_natAbs] at hl
    exact_mod_cast hl

end Whitney.Maximum.Table
