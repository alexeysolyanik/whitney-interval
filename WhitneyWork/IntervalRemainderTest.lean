import WhitneyLean
import WhitneyWork.IntervalDiscrepancy

/-! Remainder nodes. The term 64 pays for rounding the coefficient of f(0). -/
open Set MeasureTheory Whitney.Kryakin
open scoped Interval
namespace Whitney.Maximum.Flow.Node

theorem remainder_node {n m k D X B W E : ℕ} {ws : List ℕ} {data : List (ℕ × ℕ)}
    (ht : testRem n m k D W X E B data ws = true) (he : errors n k W E data = true) :
    RSite n (k/m) ((B:ℝ)/1000000) := by
  intro f H
  simp only [testRem,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨hn,hk,hl,hsize,hR⟩,h₀⟩,h₁⟩,hw⟩,hh⟩,hz,hs,hc⟩ := ht
  have hm : 0 < m := by omega
  have hk' : k ≤ m*n := le_trans (by omega : k ≤ m) (Nat.le_mul_of_pos_right _ (by omega))
  let V := value m k f
  have hv := ((Lift.unitVal V (show 1<1024 by decide)).nmul (D*W)).sub
    ((Lift.unitVal V (show 0<1024 by decide)).nmul X)
  have hsub : Lift V (pairKey (D*W) X) (D*W+X) ((D:ℝ)*W*f (k/m)-X*f 0) := by
    simpa [V,value,pairKey] using hv
  have hi := hsub.add (grid_lift H hm hsize hh)
  have hp := (total_sound H hn hm hsize hk' hw).account hi hz hs le_rfl
  have hcost : 1000000*(64*((total n m k D ws).cost:ℝ)+(scale m n:ℝ)*(D*(E:ℝ)+64))
      ≤ 64*(scale m n:ℝ)*(D*W)*B := by exact_mod_cast hc
  have δ := discrepancy H hn hk hl he h₀ h₁
  have hr : 0 < (D:ℝ)*W := by exact_mod_cast hR
  have hm' : (0:ℝ) < scale m n := by exact_mod_cast scale_pos hm n
  let z := (D:ℝ)*W*f (k/m)-X*f 0+D*approx n m f k data
  let y := (D:ℝ)*W*rem n f (k/m)
  have ht := abs_add_le (y-z) z
  rw [sub_add_cancel] at ht
  have hc' := mul_le_mul_of_nonneg_left (ht.trans (add_le_add_left δ _)) hm'.le
  apply le_of_mul_le_mul_left _ hr
  rw [← abs_of_pos hr,← abs_mul,abs_of_pos hr]
  apply le_of_mul_le_mul_left _ hm'
  exact hc'.trans (by linarith only [hcost,hp])

end Whitney.Maximum.Flow.Node
