import WhitneyLean
import WhitneyWork.MaximumColumns

/-! Interpretation of an entire certificate. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum
namespace Mesh

variable {n i h k j : ℕ} {f : ℝ → ℝ} {T : ℝ} {g : Mesh} {z V : ℕ → ℝ}

theorem Env.mean_row (H : Env g n f T z V) (hh : h ≠ 0) (hv : g.valid n i h k = true) :
    ∃ x l : ℝ, Lift V (isum (g.column n i h k) (n+1)) ((n+1)*430080) x ∧
      Lift V (if k = 15 then g.len i else unit 0) 1 l ∧ 500*|x| ≤ 779*840*l := by
  rw [valid,ite_eq_right hh] at hv
  split at hv
  · next hk =>
    subst k
    rw [Nat.ble_eq] at hv
    let L := z (i+1)-z i
    have e (u : ℕ) (hu : u ≤ i+1) (j : ℕ) (hj : j ≤ n) : z u + j*(h:ℝ) ∈ Icc (0:ℝ) T := by
      have hl := Nat.mul_le_mul_right (g.m*h) hj
      have he := H.dom (u+j*(g.m*h)) (by omega)
      rwa [mul_left_comm j g.m h,H.shift,Nat.cast_mul] at he
    have hb := H.sig.mean (e i (by omega)) (e (i+1) le_rfl)
    refine ⟨840*L*meanDifference n f (z i) h (z (i+1)) h,L,?_,(H.length i).1,?_⟩
    · unfold meanDifference
      rw [Finset.mul_sum]
      exact Lift.sum fun j hj => H.fixed_col (by omega) hv
    · have hp : 0 ≤ L := (H.length i).2
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 840*L)]
      nlinarith [mul_le_mul_of_nonneg_left hb hp]
  · next hk =>
    simp only [Bool.and_eq_true,Nat.ble_eq] at hv
    obtain ⟨⟨⟨hanc,hkn⟩,hl⟩,hu⟩ := hv
    have e (l : ℕ) (hl' : l ≤ h) (j : ℕ) (hj : j ≤ n) :
        z i - k*(l:ℝ) + j*(l:ℝ) ∈ Icc (0:ℝ) T := by
      have h₀ := Nat.mul_le_mul_left g.m hl'
      have h₁ := H.move (h := l) hj hkn ((Nat.mul_le_mul_left k h₀).trans hl)
        ((Nat.add_le_add_left (Nat.mul_le_mul_left (n-k) h₀) i).trans hu)
      exact h₁.2 ▸ H.dom _ h₁.1
    have hb := H.sig.mean (e (h-1) (by omega)) (e h le_rfl)
    refine ⟨840*meanDifference n f (z i-k*((h-1:ℕ):ℝ)) (h-1:ℕ)
      (z i-k*(h:ℝ)) h,1,?_,?_,?_⟩
    · unfold meanDifference
      rw [Finset.mul_sum]
      exact Lift.sum fun j hj => H.moving_col (by omega) hkn hh hl hu hanc
    · rw [ite_eq_right hk,← H.one]
      exact Lift.unitVal V (by decide)
    · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<840)]
      linarith

theorem weight_abs (w : ℕ) : (coeff w).natAbs = mass w := by
  unfold coeff
  split <;> simp

theorem charge (w : ℕ) {x y : ℝ} (h : |x| ≤ y) :
    (coeff w:ℝ)*x - (mass w:ℝ)*y ≤ 0 := by
  apply sub_nonpos.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul,← Int.cast_abs,← Int.natCast_natAbs,weight_abs,Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem Env.row (H : Env g n f T z V) {w : ℕ}
    (hv : g.valid n (site w) (dist w) (pivot w) = true) :
    ∃ y : ℝ, Lift V (g.dual n w) (cost w) y ∧ y ≤ 0 := by
  unfold dual cost
  dsimp only
  by_cases hh : dist w = 0
  · rw [ite_eq_left hh,ite_eq_left hh]
    simp only [valid,hh,ite_true,Nat.ble_eq] at hv
    have hl := H.length (site w)
    have h₁ := H.dom (site w) (by omega)
    have h₂ := H.dom _ hv
    have ha := H.sig.incr h₁ h₂ (sub_nonneg.mp hl.2)
    have he := H.increment (by omega : site w ≤ g.top) hv
    rw [H.sig.mean_inc h₁ h₂] at he
    have q := (he.imul (coeff w)).sub (hl.1.nmul (mass w))
    rw [weight_abs] at q
    exact ⟨_,q.incB (by omega),charge w ha⟩
  · rw [ite_eq_right hh,ite_eq_right hh]
    obtain ⟨x,l,hx,hl,he⟩ := H.mean_row hh hv
    have q := ((hx.imul 500).imul (coeff w)).sub ((hl.imul (779*840)).nmul (mass w))
    rw [weight_abs] at q
    norm_num only [Int.cast_mul,Int.cast_ofNat] at q
    refine ⟨_,q.incB ?_,charge w ?_⟩
    · rw [← Nat.left_distrib]
      apply Nat.mul_le_mul_left
      have := H.order
      norm_num
      omega
    · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<500)]
      linarith

theorem Env.rows (H : Env g n f T z V) {R : List ℕ}
    (hv : R.all (fun w => g.valid n (site w) (dist w) (pivot w)) = true) :
    ∃ y : ℝ, Lift V (total (g.dual n) R) (Sendov.total cost R) y ∧ y ≤ 0 := by
  induction R with
  | nil => exact ⟨_,Lift.zero V,le_rfl⟩
  | cons w R ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    obtain ⟨x,hx,he⟩ := H.row hv.1
    obtain ⟨y,hy,hf⟩ := ih hv.2
    exact ⟨_,hx.add hy,add_nonpos he hf⟩

theorem Env.gain (H : Env g n f T z V) (a b c d : ℕ)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    ∃ y : ℝ, Lift V (g.balance a b c d) (4*(a+1)+b+c+d) y ∧ 0 < y := by
  have h₀ := Lift.unitVal V (i := 0) (by decide)
  have h₁ := Lift.unitVal V (i := 1) (by decide)
  have h₂ := Lift.unitVal V (i := 2) (by decide)
  have h₃ := Lift.unitVal V (i := 3) (by decide)
  have q := ((((h₀.nmul (a+1)).add (h₁.nmul b)).add (h₂.nmul c)).add
    (h₃.nmul d)).sub (((h₁.add h₂).add h₃).nmul (a+1))
  obtain ⟨e,f',u,h⟩ := H.widths
  rw [Nat.cast_add (R := ℤ),Nat.cast_one (R := ℤ),H.one,h] at q
  refine ⟨_,q.incB (by omega),?_⟩
  have hh {i : ℕ} (hi : 1 ≤ i) {v : ℝ} (hv : 0 ≤ v) : v ≤ i*v :=
    le_mul_of_one_le_left hv (by exact_mod_cast hi)
  linarith [hh hb e,hh hc f',hh hd u]

theorem Env.exclude (H : Env g n f T z V) (hv : g.Verified n) : False := by
  obtain ⟨a,b,c,d,rows,hw⟩ := hv
  simp only [check,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb,hc⟩,hd⟩,_⟩,_⟩,_⟩,hv⟩,hsize⟩,he⟩ := hw
  obtain ⟨x,hx,hx'⟩ := H.rows hv
  obtain ⟨y,hy,hy'⟩ := H.gain a b c d hb hc hd
  have hl := hx.sub hy
  rw [he,sub_self] at hl
  linarith [hl.tight (by omega)]

end Mesh
end Whitney.Maximum
