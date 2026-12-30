import WhitneyLean
import WhitneyWork.MaximumSignal
import WhitneyWork.MaximumLift

/-! Interpretation of one column of a weighted difference. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum
namespace Mesh

variable {n i h k j : ℕ} {f : ℝ → ℝ} {T : ℝ} {g : Mesh} {z V : ℕ → ℝ}

structure Env (g : Mesh) (n : ℕ) (f : ℝ → ℝ) (T : ℝ) (z V : ℕ → ℝ) : Prop where
  sig : Signal n f T
  order : n ≤ 8
  mpos : 0 < g.m
  mtop : g.m ≤ 3
  htop : g.top ≤ 1020
  dom : ∀ i, i ≤ g.top → z i ∈ Icc (0:ℝ) T
  anchor : ∀ i, i ≤ g.top → (g.plus i || g.minus i) = true → f (z i) = g.atPoint i
  shift : ∀ i h : ℕ, z (i+g.m*h) = z i + h
  one : V 0 = 1
  widths : 0 ≤ V 1 ∧ 0 ≤ V 2 ∧ 0 ≤ V 3 ∧ V 1 + V 2 + V 3 = 1
  gap : ∀ i, z (i+1) - z i = V (1+i%g.m)
  prim : ∀ i, V (i+4) = Kryakin.prim f (z i)

theorem Env.length (H : Env g n f T z V) (i : ℕ) :
    Lift V (g.len i) 1 (z (i+1)-z i) ∧ 0 ≤ z (i+1)-z i := by
  rw [H.gap]
  have h := Nat.mod_lt i H.mpos
  refine ⟨Lift.unitVal V (by have := H.mtop;omega),?_⟩
  obtain ⟨h₁,h₂,h₃,_⟩ := H.widths
  have ha : 1 + i%g.m = 1 ∨ 1 + i%g.m = 2 ∨ 1 + i%g.m = 3 := by
    have := H.mtop
    omega
  rcases ha with e|e|e <;> rw [e] <;> assumption

theorem Env.increment (H : Env g n f T z V) {a b : ℕ} (ha : a ≤ g.top) (hb : b ≤ g.top) :
    Lift V (inc a b) 2 ((z b-z a) * lineMean f (z a) (z b)) := by
  rw [H.sig.mean_inc (H.dom _ ha) (H.dom _ hb),← H.prim,← H.prim]
  have := H.htop
  exact (Lift.unitVal V (i := b+4) (by omega)).sub (Lift.unitVal V (i := a+4) (by omega))

theorem Env.move (H : Env g n f T z V) (hj : j ≤ n) (hk : k ≤ n)
    (hl : k*(g.m*h) ≤ i) (hu : i+(n-k)*(g.m*h) ≤ g.top) :
    g.moving i h k j ≤ g.top ∧
    z (g.moving i h k j) = (z i - k*(h:ℝ)) + j*(h:ℝ) := by
  unfold moving
  rw [Nat.sub_mul] at hu
  have hj' := Nat.mul_le_mul_right (g.m*h) hj
  have hk' := Nat.mul_le_mul_right (g.m*h) hk
  refine ⟨by omega,?_⟩
  have he (a u : ℕ) : z (a+u*(g.m*h)) = z a + u*(h:ℝ) := by
    rw [mul_left_comm u g.m h,H.shift,Nat.cast_mul]
  have ht := he (i+j*(g.m*h)-k*(g.m*h)) k
  rw [Nat.sub_add_cancel (by omega),he] at ht
  linarith

theorem factor_small (k j : ℕ) : (fac k j).natAbs ≤ 840 := by
  unfold fac
  split
  · decide
  · exact Int.natAbs_ediv_le_natAbs _ _

theorem factor_prod (hj : j ≤ 8) (hk : k ≤ 8) (hne : j ≠ k) :
    ((fac k j:ℤ):ℝ) * ((j:ℝ)-k) = 840 := by
  have hdiv : ((j:ℤ)-k) ∣ 840 := by
    have hl : (-8:ℤ) ≤ j - (k:ℤ) := by omega
    have hu : (j:ℤ)-k ≤ 8 := by omega
    have hn : (j:ℤ)-k ≠ 0 := by omega
    generalize (j:ℤ)-k = d at *
    interval_cases d <;> first | decide | contradiction
  rw [fac,ite_eq_right (by omega)]
  exact_mod_cast Int.ediv_mul_cancel hdiv

theorem col_bound (hn : n ≤ 8) (j k : ℕ) : (bin n j * fac k j).natAbs * 2 ≤ 430080 := by
  have he : n.choose j ≤ 256 :=
    (Nat.choose_le_two_pow n j).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have he' := Nat.mul_le_mul he (factor_small k j)
  simp only [bin,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul,
    Int.natAbs_natCast]
  omega

theorem Env.single (H : Env g n f T z V) {i : ℕ} (hi : i ≤ g.top)
    (hanc : (g.plus i || g.minus i) = true) :
    Lift V (g.atPoint i * unit 0) 2 (f (z i)) := by
  have h := (Lift.unitVal V (i := 0) (by decide)).imul (g.atPoint i)
  rw [H.one,mul_one,mul_one,← H.anchor i hi hanc] at h
  apply h.incB
  unfold atPoint
  split <;> decide

theorem Env.fixed_col (H : Env g n f T z V) (hj : j ≤ n)
    (hu : i+n*(g.m*h)+1 ≤ g.top) :
    Lift V (g.column n i h 15 j) 430080
      (840*(z (i+1)-z i)*((-1:ℝ)^j * n.choose j *
        lineMean f (z i+j*(h:ℝ)) (z (i+1)+j*(h:ℝ)))) := by
  have he := Nat.mul_le_mul_right (g.m*h) hj
  have q := (H.increment (a := i+j*(g.m*h)) (b := i+j*(g.m*h)+1)
    (by omega) (by omega)).imul (bin n j * fac 15 j)
  rw [show i+j*(g.m*h)+1 = i+1+g.m*(j*h) by ring,mul_left_comm j g.m h,H.shift,H.shift,
    Nat.cast_mul] at q
  have qq := q.incB (col_bound H.order _ _)
  unfold column term
  rw [ite_eq_left (rfl : (15:ℕ) = 15)]
  rw [show i+j*(g.m*h)+1 = i+1+g.m*(j*h) by ring,mul_left_comm j g.m h]
  convert qq using 1
  simp only [bin,fac,true_or,ite_true]
  push_cast
  ring

theorem Env.moving_col (H : Env g n f T z V) (hj : j ≤ n) (hk : k ≤ n)
    (hh : h ≠ 0) (hl : k*(g.m*h) ≤ i) (hu : i+(n-k)*(g.m*h) ≤ g.top)
    (hanc : (g.plus i || g.minus i) = true) :
    Lift V (g.column n i h k j) 430080
      (840*((-1:ℝ)^j * n.choose j *
        lineMean f ((z i-k*((h-1:ℕ):ℝ))+j*((h-1:ℕ):ℝ))
          ((z i-k*(h:ℝ))+j*(h:ℝ)))) := by
  have hn := H.order
  have hne : k ≠ 15 := by omega
  unfold column term
  rw [ite_eq_right hne]
  split
  · next he =>
    subst j
    rw [sub_add_cancel,sub_add_cancel,lineMean_self]
    have q := ((H.single (i := i) (by omega) hanc).imul (bin n k * fac k k)).incB
      (col_bound H.order _ _)
    convert q using 1
    simp [fac,bin]
    ring
  · next he =>
    have h₀ := Nat.mul_le_mul_left g.m (Nat.sub_le h 1)
    have h₁ := H.move (h := h-1) hj hk ((Nat.mul_le_mul_left k h₀).trans hl)
      ((Nat.add_le_add_left (Nat.mul_le_mul_left (n-k) h₀) i).trans hu)
    have h₂ := H.move hj hk hl hu
    have q := ((H.increment h₁.1 h₂.1).imul (bin n j * fac k j)).incB (col_bound H.order _ _)
    rw [h₁.2,h₂.2] at q
    convert q using 1
    rw [show z i - k*(h:ℝ)+j*(h:ℝ) - (z i-k*((h-1:ℕ):ℝ)+j*((h-1:ℕ):ℝ)) =
        (j:ℝ)-k by rw [Nat.cast_sub (by omega : 1 ≤ h)];push_cast;ring]
    simp only [bin,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
    linear_combination - ((-1:ℝ)^j * n.choose j * lineMean f
      (z i-k*((h-1:ℕ):ℝ)+j*((h-1:ℕ):ℝ)) (z i-k*(h:ℝ)+j*(h:ℝ))) *
      factor_prod (hj.trans hn) (hk.trans hn) he

end Mesh
end Whitney.Maximum
