import WhitneyLean
import WhitneyWork.IntervalBill

/-! The two nodal estimates which contain no integral remainder. -/
open Set Whitney.Kryakin
namespace Whitney.Maximum.Flow.Node

variable {n m k D X R B : ℕ} {f : ℝ → ℝ} {ws : List ℕ}

def below (n m k R X : ℕ) :=
  decide (k < m*middle n ∧
    (X:ℤ)*scale m n * ((m:ℤ)*middle n-k) ≤ (R:ℤ)*factors m k n*(m*middle n))

theorem below_phi (hn : 9 ≤ n) (hm : 0 < m) (h : below n m k R X = true) :
    (X:ℝ) ≤ R * phi n (k/m) := by
  obtain ⟨hl,he⟩ := of_decide_eq_true h
  have hh : (X:ℝ)*scale m n * ((m:ℝ)*middle n-k) ≤
      (R:ℝ)*factors m k n*(m*middle n) := by exact_mod_cast he
  rw [factors_cast hm,full_omitted (middle_index hn)] at hh
  have hv : (1:ℝ)-(k:ℝ)/m/middle n =
      ((m:ℝ)*middle n-k)/(m*middle n) := by
    have hp : 0 < middle n := (mem_indices.mp (middle_index hn)).1
    field_simp
  have hp : 0 < (m:ℝ)*middle n-k := sub_pos.mpr (by exact_mod_cast hl)
  have hc : 0 < (scale m n:ℝ) := by exact_mod_cast scale_pos hm n
  have hw : (0:ℝ) < m*middle n := lt_of_le_of_lt (by positivity) (sub_pos.mp hp)
  have hmid : 0 < middle n := (mem_indices.mp (middle_index hn)).1
  rw [hv] at hh
  apply le_of_mul_le_mul_right _ (mul_pos hc hp)
  unfold phi
  convert hh using 1
  · ring
  field_simp

def pairKey (R X : ℕ) := (R:ℤ)*unit 1-(X:ℤ)*unit 0

def check (n m k D R X B : ℕ) (ws : List ℕ) :=
  let p := total n m k D ws
  decide (9 ≤ n ∧ 0 < m ∧ k ≤ m*n ∧ m*n+2 < 1024 ∧ 0 < R) &&
  ws.all (usable n m k D) &&
  decide (p.key=pairKey R X ∧ p.size+(R+X)<2^128 ∧
    1000000*p.cost ≤ scale m n*(R*B+1000000*X))

theorem check_sound (h : check n m k D R X B ws = true) (H : Normalized n f) :
    |(R:ℝ)*f (k/m)-X*f 0| ≤ R*((B:ℝ)/1000000)+X := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn,hm,hk,hl,hR⟩,hw⟩,hz,hs,hc⟩ := h
  let V := value m k f
  have hv := ((Lift.unitVal V (show 1<1024 by decide)).nmul R).sub
    ((Lift.unitVal V (show 0<1024 by decide)).nmul X)
  have hsub : Lift V (pairKey R X) (R+X) ((R:ℝ)*f (k/m)-X*f 0) := by
    simpa [V,value,pairKey] using hv
  have he := (total_sound H hn hm hl hk hw).account hsub hz hs le_rfl
  have hu : 1000000*((total n m k D ws).cost:ℝ) ≤
      (scale m n:ℝ)*(R*(B:ℝ)+1000000*X) := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < scale m n by exact_mod_cast scale_pos hm n)
  linarith only [he,hu]

theorem check_pair (h : check n m k D R X B ws = true) (hh : below n m k R X = true) :
    Site n (k/m) ((B:ℝ)/1000000) := by
  intro g H
  have e := check_sound h H
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn,hm,_,_,hp⟩,_⟩,_⟩ := h
  have hs := below_phi hn hm hh
  have hu := uniform (by omega : 0 < n) H (show (0:ℝ) ∈ Icc (0:ℝ) n from ⟨le_rfl,by positivity⟩)
  have hc := mul_le_of_le_one_right (sub_nonneg.mpr hs) hu
  rw [← abs_of_nonneg (sub_nonneg.mpr hs),← abs_mul,abs_of_nonneg (sub_nonneg.mpr hs)] at hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < R by positivity)
  rw [← abs_of_pos (show (0:ℝ) < R by positivity),← abs_mul,abs_of_pos (show (0:ℝ) < R by positivity)]
  rw [abs_le] at hc e ⊢
  constructor <;> linarith only [e,hc]

theorem check_single (h : check n m k D R 0 B ws = true) (H : Normalized n f) :
    |f (k/m)| ≤ (B:ℝ)/1000000 := by
  have e := check_sound h H
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hp : (0:ℝ) < R := by exact_mod_cast h.1.1.2.2.2.2
  rw [Nat.cast_zero,zero_mul,sub_zero,add_zero,abs_mul,abs_of_pos hp] at e
  exact le_of_mul_le_mul_left e hp

end Whitney.Maximum.Flow.Node
