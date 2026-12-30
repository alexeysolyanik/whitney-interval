import WhitneyLean
import WhitneyWork.MaximumCharge

/-! Comparing products on two coordinates of the moving grid. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Shift

variable {n i j : ℕ} {p q t : ℝ} {S : Finset ℕ}

structure Zone (n : ℕ) (p q t : ℝ) : Prop where
  hn : 250 ≤ n
  hi : harmonicSum n ≤ 9
  hp : p ∈ Icc (0:ℝ) (1/8)
  ha : p * harmonicSum n ≤ 7/10
  ht : t ∈ Icc (0:ℝ) 1
  hq : q ≤ 1
  coord : q = p+(1-p/n)*t

theorem grid_unit (hS : S ⊆ indices n) (ht : t ∈ Icc (0:ℝ) 1) :
    gridProduct S t ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ hi => unit_factor_nonneg ht.2 (mem_indices.mp (hS hi)).1),
    Finset.prod_le_one₀ (fun _ hi => unit_factor_nonneg ht.2 (mem_indices.mp (hS hi)).1)
      (fun _ _ => sub_le_self _ (div_nonneg ht.1 (Nat.cast_nonneg _)))⟩

theorem Zone.link (Z : Zone n p q t) : p ≤ q ∧ q ≤ p+t := by
  have hn : (250:ℝ) ≤ n := by exact_mod_cast Z.hn
  have hh : p/n ≤ 1 := (div_le_one (by linarith : 0 < (n:ℝ))).mpr (by linarith [Z.hp.2])
  rw [Z.coord]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hh) Z.ht.1),
    add_le_add le_rfl (mul_le_of_le_one_left Z.ht.1 (sub_le_self _
      (div_nonneg Z.hp.1 (Nat.cast_nonneg _))))⟩

theorem Zone.p_mem (Z : Zone n p q t) : p ∈ Icc (0:ℝ) 1 :=
  ⟨Z.hp.1,by linarith [Z.hp.2]⟩

theorem Zone.grid_gap (Z : Zone n p q t) (hS : S ⊆ indices n) :
    gridProduct S q ≤ gridProduct S t * gridProduct S p ∧
    gridProduct S t * gridProduct S p - gridProduct S q ≤
      p*t*∑ i ∈ S, (recip i)^2 := by
  induction S using Finset.induction_on with
  | empty => simp [gridProduct]
  | @insert i S hi ih =>
    obtain ⟨h₁,h₂⟩ := Finset.insert_subset_iff.mp hS
    obtain ⟨hl,hu⟩ := ih h₂
    have hc := grid_unit h₂ (t := q) ⟨Z.hp.1.trans Z.link.1,Z.hq⟩
    have hm := grid_unit h₂ Z.ht
    have hv := grid_unit h₂ Z.p_mem
    have hi0 := (mem_indices.mp h₁).1
    have ht := unit_factor_nonneg Z.ht.2 hi0
    have hp := unit_factor_nonneg Z.p_mem.2 hi0
    have hq := unit_factor_nonneg Z.hq hi0
    let A := (1-t/i)*(1-p/i)
    have hA := mul_nonneg ht hp
    have hA' : A ≤ 1 := (mul_le_of_le_one_left hp
      (sub_le_self _ (div_nonneg Z.ht.1 (Nat.cast_nonneg (α := ℝ) i)))).trans
        (sub_le_self _ (div_nonneg Z.hp.1 (Nat.cast_nonneg _)))
    have he : A-(1-q/i) = p*t*recip i*(recip i-recip n) := by
      unfold A recip
      rw [Z.coord]
      ring
    have hr := recip_anti hi0 (mem_indices.mp h₁).2
    have h0 := mul_nonneg Z.hp.1 Z.ht.1
    have hi' : 0 ≤ recip i := by unfold recip;positivity
    have hn' : 0 ≤ recip n := by unfold recip;positivity
    have hx : 0 ≤ A-(1-q/i) := by
      rw [he];exact mul_nonneg (mul_nonneg h0 hi') (sub_nonneg.mpr hr)
    have hy : A-(1-q/i) ≤ p*t*(recip i)^2 := by
      rw [he];linarith only [mul_nonneg (mul_nonneg h0 hi') hn']
    have hw (v : ℝ) : gridProduct (insert i S) v = (1-v/i)*gridProduct S v :=
      Finset.prod_insert hi
    rw [hw,hw,hw,Finset.sum_insert hi,mul_mul_mul_comm (1-t/i) (gridProduct S t)]
    constructor
    · exact mul_le_mul (sub_nonneg.mp hx) hl hc.1 hA
    · change A*(gridProduct S t*gridProduct S p)-(1-q/i)*gridProduct S q ≤ _
      have h3 := mul_le_of_le_one_left (sub_nonneg.mpr hl) hA'
      have h4 := mul_le_of_le_one_right hx hc.2
      linarith only [h3,h4,hu,hy]

theorem grid_delete (hS : S ⊆ indices n) (ht : t ∈ Icc (0:ℝ) 1) (hj : 0 < j) :
    gridProduct (S.erase j) t - gridProduct S t ≤ t*recip j := by
  by_cases hm : j ∈ S
  · have hh := grid_unit (Finset.erase_subset j S |>.trans hS) ht
    have he : gridProduct S t = (1-t/j)*gridProduct (S.erase j) t :=
      (Finset.mul_prod_erase _ (fun i : ℕ => 1-t/i) hm).symm
    rw [he,recip,mul_one_div]
    linarith only [mul_le_of_le_one_right (div_nonneg ht.1
      (Nat.cast_nonneg (α := ℝ) j)) hh.2]
  · rw [Finset.erase_eq_of_notMem hm,sub_self]
    exact mul_nonneg ht.1 (by unfold recip; positivity)

theorem grid_base (hS : S ⊆ indices n) (ht : t ∈ Icc (0:ℝ) 1) :
    fullProduct n t ≤ gridProduct S t := by
  unfold fullProduct gridProduct
  exact Finset.prod_le_prod_of_subset_of_le_one₀ hS (fun i hi =>
    unit_factor_nonneg ht.2 (mem_indices.mp hi).1)
    (fun _ _ _ => sub_le_self _ (div_nonneg ht.1 (Nat.cast_nonneg _)))

theorem Zone.gap_lower (Z : Zone n p q t) (hS : S ⊆ indices n) :
    phi n t * gridProduct S p - gridProduct S q ≤ t*(1/125+5/3*p) := by
  have hm : middle n ∈ indices n :=
    mem_indices.mpr (by have := Z.hn; unfold middle; omega)
  have he : phi n t - gridProduct S t ≤ t*(1/125) := by
    have hl := grid_delete (Finset.Subset.refl (indices n)) Z.ht (mem_indices.mp hm).1
    have ht := mul_le_mul_of_nonneg_left (middle_large Z.hn) Z.ht.1
    change phi n t - fullProduct n t ≤ _ at hl
    linarith only [hl,ht,grid_base hS Z.ht]
  have hp := grid_unit hS Z.p_mem
  have hs := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (recip i)^2)
    hS (fun i _ _ => sq_nonneg _)).trans (sq_grid_bound n)
  have hl := (Z.grid_gap hS).2
  linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg Z.hp.1 Z.ht.1),hl,
    mul_le_mul_of_nonneg_right he hp.1,
    mul_le_of_le_one_right (mul_nonneg Z.ht.1 (by norm_num : (0:ℝ) ≤ 1/125)) hp.2]

theorem Zone.gap_upper (Z : Zone n p q t) (hS : S ⊆ indices n) {c : ℝ} (hc : 0 ≤ c)
    (he : gridProduct S t - fullProduct n t ≤ t*c) :
    gridProduct S q - phi n t * gridProduct S p ≤ t*c := by
  have hp := grid_unit hS Z.p_mem
  have hl : fullProduct n t ≤ phi n t := grid_base (Finset.erase_subset _ _) Z.ht
  have hh : gridProduct S t - phi n t ≤ t*c := by linarith
  linarith only [(Z.grid_gap hS).1,mul_le_mul_of_nonneg_right hh hp.1,
    mul_le_of_le_one_right (mul_nonneg Z.ht.1 hc) hp.2]

end Shift
end Whitney.Maximum
