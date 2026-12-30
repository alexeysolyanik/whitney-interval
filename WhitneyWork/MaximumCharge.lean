import WhitneyLean
import WhitneyWork.MaximumMotion

open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Shift

variable {n j : ℕ}

def charge (n j : ℕ) := h n j * Kryakin.alpha n j / (j:ℝ)

theorem charge_pair (hj : 0 < j) (hm : j < middle n) :
    charge n j + charge n (n-j) ≤
      weight n j + weight n (n-j) + 4*(j:ℝ)/((n:ℝ)^2) := by
  have he : 2*j ≤ n := by unfold middle at hm;omega
  have hjn : j ≤ n := by omega
  have h0 : 0 < n := by omega
  have h1 : (j:ℝ)*2 ≤ n := by exact_mod_cast (show j*2 ≤ n by omega)
  have hp : (0:ℝ) < n-(j:ℝ) := by have : (0:ℝ)< j := by positivity
                                  linarith
  have h2 : (0:ℝ) < n := by positivity
  have hs : weight n j + weight n (n-j) = Kryakin.alpha n j * (recip j - recip (n-j)) := by
    unfold weight
    have hu := recip_anti hj hm.le
    have hl := recip_anti (i := middle n) (j := n-j) (by omega) (by unfold middle; omega)
    rw [alpha_symm hjn, abs_of_nonneg (sub_nonneg.mpr hu), abs_of_nonpos (sub_nonpos.mpr hl)]
    ring
  rw [hs,charge,charge,alpha_symm hjn]
  unfold h recip
  rw [Nat.cast_sub hjn]
  have hc := (alpha_bounds n j).2
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (j:ℝ)^2),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (j:ℝ)^2*n),
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (j:ℝ))]

theorem triangle_sum (n k : ℕ) :
    partialSum (fun j => 4*(j:ℝ)/((n:ℝ)^2)) k =
    2*(k:ℝ)*(k+1)/(n:ℝ)^2 := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    rw [partial_succ,ih]
    push_cast
    ring

theorem charge_total (hn : 250 ≤ n) :
    ∑ i ∈ indices n, charge n i ≤ 153/100 := by
  have hp : 0 < n := by omega
  have h0 : 0 < (n:ℝ) := by positivity
  have hu : 250 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm : 0 < middle n := by unfold middle; omega
  have ht := partial_reverse (m := n-middle n) (k := middle n-1) (n := n) (charge n)
    (by unfold middle; omega)
  have hs : partialSum (charge n) (n-middle n) ≤ partialSum (charge n) (middle n-1) + 1/(n:ℝ) := by
    rcases (show n-middle n = middle n-1 ∨ n-middle n = middle n by unfold middle; omega)
        with h'|h'
    · rw [h']; exact le_add_of_nonneg_right (by positivity)
    · have hq := partial_succ (charge n) (middle n-1)
      rw [Nat.sub_add_cancel hm] at hq
      rw [h',hq]
      refine add_le_add le_rfl ?_
      have he : (n:ℝ) ≤ 2*(middle n:ℝ) := by
        exact_mod_cast (show n ≤ 2*middle n by unfold middle; omega)
      have hr := mul_le_of_le_one_right (node_safe (by unfold middle;omega : middle n ≤ n)).1
        (alpha_bounds n (middle n)).2
      refine (div_le_div_of_nonneg_right hr (Nat.cast_nonneg _)).trans ?_
      unfold h
      field_simp
      linarith
  have he : partialSum (charge n) (middle n-1) +
      partialSum (fun j => charge n (n-j)) (middle n-1) ≤
      partialSum (fun j => weight n j + weight n (n-j)) (middle n-1) +
      partialSum (fun j => 4*(j:ℝ)/((n:ℝ)^2)) (middle n-1) := by
    unfold partialSum
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have := Finset.mem_range.mp hi
    exact charge_pair (Nat.succ_pos _) (by omega)
  have hk : 2*((middle n-1:ℕ):ℝ)+1 ≤ n := by
    exact_mod_cast (show 2*(middle n-1)+1 ≤ n by unfold middle; omega)
  have hh : partialSum (fun j => 4*(j:ℝ)/((n:ℝ)^2)) (middle n-1) ≤ 1/2 := by
    rw [triangle_sum,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((n:ℝ) - 2*↑(middle n-1:ℕ)-1),
      pow_le_pow_left₀ (by positivity) hk 2]
  have hc : charge n n = 0 := by simp [charge,h,div_self h0.ne']
  have hb : (harmonicSum n-1)/(n:ℝ) ≤ 1/40 := (div_le_iff₀ h0).mpr
    (by linarith [(harmonic_large hn).2])
  rw [sum_indices]
  change partialSum (charge n) n ≤ _
  linarith only [ht,hs,he,hh,hc,hb,paired_total (by omega : 4 ≤ n),
    one_div_le_one_div_of_le (by norm_num) hu]

end Shift
end Whitney.Maximum
