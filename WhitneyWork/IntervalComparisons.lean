import WhitneyLean
import WhitneyWork.IntervalCut

/-! Uniform comparison over a closed band of relative distances.
The remaining comparisons are scalar bounds at fixed endpoints, together
with one-variable estimates for the remainders and the shifted cost. -/
open Set Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

open Shift
variable {n : ℕ} {u v x y Y l d s L t a b : ℝ}

def tailAt (n : ℕ) (u a : ℝ) :=
  ∀ x ∈ Icc u 1, RSite n x a

def leftCost (n : ℕ) (l d u : ℝ) :=
  ∀ t ∈ Icc l d, 0 < t → ∃ c : ℝ, Site n t c ∧
    1+shiftNumerator n t u / h n u+c ≤ cap

def rightCost (n : ℕ) (l d u : ℝ) :=
  let Y := u+h n u*l
  let L := 1+d/u-d/n
  ∃ a b : ℝ, tailAt n u a ∧ tailAt n Y b ∧
    cutVariation n u L (u*(phi n u-phi n Y)) + a + b ≤ cap

theorem ratio_le (hu : 0 < u) (hx : u ≤ x) (hx' : x ≤ 1) (hn : 9 ≤ n)
    (ht : t ≤ d) (hd : 0 ≤ d) :
    (x+h n x*t)/x ≤ 1+d/u-d/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have he := hu.trans_le hx
  have hh : 0 ≤ h n x :=
    sub_nonneg.mpr ((div_le_one hn').mpr (hx'.trans (by exact_mod_cast (show 1 ≤ n by omega))))
  have hf := div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left ht hh) x) he.le
  calc
    _ ≤ (x+h n x*d)/x := hf
    _ = 1+d/x-d/n := by unfold h; field_simp;ring
    _ ≤ _ := by linarith only [div_le_div_of_nonneg_left hd hu hx]

theorem on_right (hn : 9 ≤ n) (hu : 0 < u) (hv : v < 1)
    (he : v*totalPole (support n) v ≤ 1) (hl : 0 ≤ l)
    (ht : t ∈ Icc l d) (hc : rightCost n l d u) : standing n u v t := by
  intro x hx y hy hy'
  subst y
  let Y := u+h n u*l
  have hx' := hx.2.trans hv.le
  have h₀ := hu.trans_le hx.1
  have hs : 1 ≤ (x+h n x*t)/x := by
    have hh : 0 ≤ h n x := sub_nonneg.mpr ((div_le_one
      (by exact_mod_cast (show 0<n by omega) : 0 < (n:ℝ))).mpr
      (hx'.trans (by exact_mod_cast (show 1 ≤ n by omega))))
    exact (one_le_div h₀).mpr (le_add_of_nonneg_right (mul_nonneg hh (hl.trans ht.1)))
  have ht' : t ≤ 1 := by
    have hh : 0 < h n x := sub_pos.mpr ((div_lt_one
      (by exact_mod_cast (show 0<n by omega) : 0 < (n:ℝ))).mpr
      ((hx.2.trans_lt hv).trans_le (by exact_mod_cast (show 1 ≤ n by omega))))
    have hp : x/(n:ℝ) ≤ x := div_le_self h₀.le (by exact_mod_cast (show 1 ≤ n by omega))
    apply le_of_mul_le_mul_left _ hh
    unfold h at *
    linarith only [hy',hp]
  have hY : Y ≤ x+h n x*t := cutoff_order hn hu.le hx.1 hx' ht.1 ht'
  have hu' : u ≤ Y := by
    have hh : 0 ≤ h n u := sub_nonneg.mpr ((div_le_one
      (by exact_mod_cast (show 0<n by omega) : 0 < (n:ℝ))).mpr
      (hx.1.trans (hx'.trans (by exact_mod_cast (show 1 ≤ n by omega)))))
    exact le_add_of_nonneg_right (mul_nonneg hh hl)
  obtain ⟨a,b,left,right,cost⟩ := hc
  refine ⟨a,b,left _ ⟨hx.1,hx'⟩, right _ ⟨hY,hy'⟩,?_⟩
  have hlim := ratio_le hu hx.1 hx' hn ht.2 (hl.trans (ht.1.trans ht.2))
  have hl' : 0 ≤ u*(phi n u-phi n Y) :=
    mul_nonneg hu.le (sub_nonneg.mpr (phi_decrease n hu' (hY.trans hy')))
  have hh := phi_mass hn hu hx.1 hx.2 hv he hl ht.1 hy'
  have hg := area_compare hn hu hx.1 hs
    (by rw [le_div_iff₀ (by linarith : 0 < (x+h n x*t)/x),
         mul_div_cancel₀ _ h₀.ne'];exact hy') hlim hl' hh
  exact le_trans (add_le_add_left (add_le_add_left hg _) _) cost

structure Band (n : ℕ) (v l d u : ℝ) : Prop where
  hl : 0 ≤ l
  hu : 0 < u
  small : u ≤ 1/4
  length : u*harmonicSum n ≤ 1/4
  hv : u ≤ v
  left : leftCost n l d u
  right : rightCost n l d u

def Tables (n : ℕ) :=
  ∃ v c : ℝ, 0 < v ∧ v ≤ 1/2 ∧ v*totalPole (support n) v ≤ 1 ∧ tailAt n v c ∧
  2*phi n v+2*c ≤ cap ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∃ l d u : ℝ,
      t ∈ Icc l d ∧ Band n v l d u

theorem tests_of_tables (hn : 9 ≤ n) (h : Tables n) : Tests n := by
  obtain ⟨v,c,hv,hv',he,tail,cost,cover⟩ := h
  refine ⟨v,c,hv,hv',tail,cost,?_⟩
  intro t ht
  obtain ⟨l,d,u,inBand,rows⟩ := cover t ht
  obtain ⟨s,site,limit⟩ := rows.left t inBand ht.1
  exact ⟨u,rows.hu,rows.hv,
    moving_of_site hn rows.hu.le rows.small rows.length ⟨ht.1.le,ht.2⟩ site limit,
    on_right hn rows.hu (by linarith) he rows.hl inBand rows.right⟩

theorem first_of_tables (hn : 9 ≤ n) (h : Tables n) : FirstCell n :=
  first_cell hn (tests_of_tables hn h)

end Whitney.Maximum.Flow
