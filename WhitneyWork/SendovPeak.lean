import WhitneyLean
import WhitneyWork.SendovPacking

open Set
noncomputable section
namespace Whitney.Sendov

/-- The only properties needed of the error u = f - L₂ f. -/
structure ErrorData (g : ℝ → ℝ) (w M : ℝ) : Prop where
  nonneg : 0 ≤ w
  size : ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ M
  first : g 0 = 0
  middle : g (1/2) = 0
  last : g 1 = 0
  diff_le : ∀ x h : ℝ, (∀ j : ℕ, j ≤ 3 → x + j*h ∈ Icc (0:ℝ) 1) →
    |diff 3 h g x| ≤ w

variable {g : ℝ → ℝ} {w s M : ℝ} {l r : Grid} {p q : ℕ}

theorem ErrorData.row (H : ErrorData g w M) {a b c d : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hb : a+c = 2*b) (hc : b+d = 2*c) :
    |g a - 3*g b + 3*g c - g d| ≤ w := by
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hd, hd'⟩ := hd
  have E := H.diff_le a (b-a) (by
    intro j hj
    have hj' : (j:ℝ) ≤ 3 := by exact_mod_cast hj
    have hj0 : 0 ≤ (j:ℝ) := by positivity
    have e : a + j*(b-a) = ((3-j)*a + j*d)/3 := by
      rw [show d = 3*b-2*a by linarith]; ring
    rw [e]
    constructor <;> nlinarith)
  norm_num [diff, Finset.sum_range_succ, Nat.choose] at E
  rw [show a+2*(b-a) = c by linarith,
      show a+3*(b-a) = d by linarith] at E
  simpa only [sub_eq_add_neg] using E

def Grid.point (l : Grid) (i : ℕ) : ℝ := l.atIdx i / (l.den:ℝ)

def mix (s a b : ℝ) := (1-s)*a+s*b

def arg (l r : Grid) (s : ℝ) (i : ℕ) := mix s (l.point i) (r.point i)

theorem Grid.coords (h : l.nodes q = true) :
    0 < l.den ∧ l.point 0 = 0 ∧ l.point 1 = 1/2 ∧ l.point 2 = 1 ∧
      l.point 3 = 1/(q:ℝ) := by
  simp only [Grid.nodes, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hd, h0⟩, h1⟩, h2⟩, h3⟩ := h
  have hd' : 0 < (l.den:ℝ) := by exact_mod_cast (show 0 < l.den from hd)
  refine ⟨hd, by simp [Grid.point,h0], ?_, by simp [Grid.point,h2,hd'.ne'], ?_⟩
  · rw [Grid.point, div_eq_div_iff hd'.ne' (by norm_num), mul_comm, one_mul]
    exact_mod_cast h1
  · by_cases hq : q = 0
    · simp [hq, Nat.beq_eq] at h3
      simp [Grid.point,h3,hq]
    · simp [hq,Nat.beq_eq] at h3
      rw [Grid.point, div_eq_div_iff hd'.ne' (by positivity), one_mul]
      exact_mod_cast h3

theorem Grid.mem {i : ℕ} (h : l.atIdx i ≤ l.den) :
    l.point i ∈ Icc (0:ℝ) 1 := by
  unfold Grid.point
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)⟩

theorem mix_mem (hs : s ∈ Icc (0:ℝ) 1) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) : mix s a b ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hs0,hs1⟩ := hs
  obtain ⟨ha0,ha1⟩ := ha
  obtain ⟨hb0,hb1⟩ := hb
  unfold mix
  constructor <;> nlinarith

theorem Grid.mid {a b c : ℕ} (h : l.atIdx a + l.atIdx c = 2*l.atIdx b) :
    l.point a + l.point c = 2*l.point b := by
  unfold Grid.point
  rw [← add_div, ← mul_div_assoc]
  congr 1
  exact_mod_cast h

theorem arg_mid {a b c : ℕ}
    (hl : l.atIdx a + l.atIdx c = 2*l.atIdx b)
    (hr : r.atIdx a + r.atIdx c = 2*r.atIdx b) :
    arg l r s a + arg l r s c = 2 * arg l r s b := by
  unfold arg mix
  linear_combination (1-s) * (Grid.mid hl) + s * (Grid.mid hr)

theorem idx_lt (z k : ℕ) : idx z k < 4096 :=
  Nat.mod_lt _ (by decide)

theorem paid_row (H : ErrorData g w M) (hs : s ∈ Icc (0:ℝ) 1)
    (hz : ∀ j : ℕ, j < 3 → g (arg l r s j) = 0) {z : ℕ}
    (h : fits l r z = true) :
    Paid (g ∘ arg l r s) w M (plus z) (minus z) (weight z) (steps z) (rest z) := by
  let V := g ∘ arg l r s
  simp only [fits,Grid.fits,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨ha,hl⟩,⟨ha',hr⟩⟩ := h
  have hx := mix_mem hs (Grid.mem ha) (Grid.mem ha')
  have P := Represents.single V (idx_lt z 0) (weight z)
  by_cases hd : idx z 3 = 4095
  · have hc : |(weight z:ℝ) * V (idx z 0)| ≤
        (steps z:ℝ) * w + (rest z:ℝ) * M := by
      by_cases hj : idx z 0 < 3
      · simp [steps,rest,hd,hj,V,hz _ hj]
      · have hb : |V (idx z 0)| ≤ M := H.size _ hx
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (weight z))]
        simpa [steps,rest,hd,hj] using
          mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (weight z))
    have Q := P.mono (show weight z ≤ 4*weight z by omega)
    have R := Represents.zero V (4*weight z)
    by_cases hj : idx z 1 = 0
    · simp only [plus,minus,hd,hj,ite_true]
      exact ⟨_,_,Q,R,by simpa only [sub_zero] using hc⟩
    · simp only [plus,minus,hd,hj,ite_true,ite_false]
      exact ⟨_,_,R,Q,by simpa only [zero_sub,abs_neg] using hc⟩
  · simp only [hd,ite_false,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hl hr
    obtain ⟨⟨hd₁,hb₁⟩,hc₁⟩ := hl
    obtain ⟨⟨hd₂,hb₂⟩,hc₂⟩ := hr
    have hrow : |V (idx z 0) - 3*V (idx z 1) + 3*V (idx z 2) - V (idx z 3)| ≤ w :=
      H.row hx (mix_mem hs (Grid.mem hd₁) (Grid.mem hd₂)) (arg_mid hb₁ hb₂) (arg_mid hc₁ hc₂)
    have L := P.add (Represents.single V (idx_lt z 2) (3*weight z))
    have R := (Represents.single V (idx_lt z 1) (3*weight z)).add
        (Represents.single V (idx_lt z 3) (weight z))
    simp only [plus,minus,steps,rest,hd,ite_false]
    refine ⟨_,_,L.mono (by omega),R.mono (by omega),?_⟩
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_mul, Nat.cast_ofNat]
    have hmul := mul_le_mul_of_nonneg_left hrow (Nat.cast_nonneg (α := ℝ) (weight z))
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (weight z))] at hmul
    rw [← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (weight z))] at hmul
    convert hmul using 2
    ring

theorem paid_sum (H : ErrorData g w M) (hs : s ∈ Icc (0:ℝ) 1)
    (hz : ∀ j : ℕ, j < 3 → g (arg l r s j) = 0) {zs : List ℕ}
    (h : zs.all (fits l r) = true) :
    Paid (g ∘ arg l r s) w M (total plus zs) (total minus zs) (total weight zs)
      (total steps zs) (total rest zs) := by
  induction zs with
  | nil => exact ⟨_,_,Represents.zero _ _,Represents.zero _ _,by simp [total]⟩
  | cons z zs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    exact (paid_row H hs hz h.1).add (ih h.2)

/-- Move the residual mass R to the left of S M ≤ A w + R M. -/
theorem absorb {A R S num den : ℕ} (hw : 0 ≤ w) (hd : 0 < den)
    (h : (S:ℝ)*M ≤ A*w + R*M) (hr : R+1 ≤ S)
    (hk : den*A ≤ num*(S-R)) : M ≤ (num:ℝ)/den*w := by
  have hs : (R:ℝ) < S := by exact_mod_cast (show R < S from hr)
  have he : (den:ℝ)*A ≤ (num:ℝ)*(S-R:ℝ) := by
    rw [← Nat.cast_sub (show R ≤ S by omega)]
    exact_mod_cast hk
  have hd' : 0 < (den:ℝ) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hd']
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hs)).mp
  linarith only [mul_le_mul_of_nonneg_right he hw, mul_le_mul_of_nonneg_left h hd'.le]

variable {num den : ℕ}

/-- q = 0 denotes the leftmost endpoint 0 (real division by zero in Lean). -/
def Covered (q p num den : ℕ) : Prop :=
  ∀ (g : ℝ → ℝ) (w M : ℝ), ErrorData g w M → ∀ x ∈ Icc (1/(q:ℝ)) (1/(p:ℝ)),
    |g x| = M → M ≤ (num:ℝ)/den*w

theorem Covered.join {k : ℕ} (a : Covered q k num den) (b : Covered k p num den) :
    Covered q p num den := by
  intro g w M H x hx hM
  rcases le_total x (1/(k:ℝ)) with h | h
  · exact a g w M H x ⟨hx.1,h⟩ hM
  · exact b g w M H x ⟨h,hx.2⟩ hM

theorem mix_exists {x a b : ℝ} (hx : x ∈ Icc a b) :
    ∃ s ∈ Icc (0:ℝ) 1, x = mix s a b := by
  rcases (hx.1.trans hx.2).eq_or_lt with he | h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [mix,le_antisymm (hx.2.trans he.ge) hx.1]⟩
  have hb := sub_pos.mpr h
  refine ⟨(x-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr hx.1) hb.le,
    (div_le_one hb).mpr (by linarith only [hx.2])⟩, ?_⟩
  unfold mix
  linarith only [div_mul_cancel₀ (x-a) hb.ne']

theorem Checked.cover (C : Checked q p num den) (hd : 0 < den) : Covered q p num den := by
  intro g w M H x hx hM
  obtain ⟨s,hs,rfl⟩ := mix_exists hx
  obtain ⟨S,l,r,zs,h⟩ := C
  simp only [check,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hl,hr⟩,hf⟩,he⟩,hc⟩,hb⟩,hk⟩ := h
  obtain ⟨-,l0,l1,l2,l3⟩ := Grid.coords hl
  obtain ⟨-,r0,r1,r2,r3⟩ := Grid.coords hr
  have e (x : ℝ) : mix s x x = x := by unfold mix; ring
  have hz : ∀ i : ℕ, i < 3 → g (arg l r s i) = 0 := by
    intro i hi
    interval_cases i <;>
      simp only [arg,l0,l1,l2,r0,r1,r2,e,H.first,H.middle,H.last]
  have hh := (paid_sum H hs hz hf).cancel he hc
  simp only [Function.comp_apply,arg,l3,r3,hM] at hh
  exact absorb H.nonneg hd hh hb hk

end Whitney.Sendov
