import WhitneyLean
import WhitneyWork.IntervalVariationSum

/-! A Bernstein upper bound for the integrand in the propagation formula. -/
open Set Whitney.Kryakin
open scoped Interval
noncomputable section
namespace Whitney.Maximum.Flow

variable {n j d : ℕ} {a b z : ℝ} {p q : ℕ → ℝ}

theorem order_bern (h : ∀ i ≤ d, p i ≤ q i) (hz : z ∈ Icc (0:ℝ) 1) :
    bernValue d p z ≤ bernValue d q z := by
  refine Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right
    (h _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) ?_)
  exact mul_nonneg (pow_nonneg hz.1 _) (pow_nonneg (sub_nonneg.mpr hz.2) _)

theorem abs_bern (d : ℕ) (p : ℕ → ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    |bernValue d p z| ≤ bernValue d (fun i => |p i|) z := by
  unfold bernValue
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg
    (mul_nonneg (pow_nonneg hz.1 i) (pow_nonneg (sub_nonneg.mpr hz.2) (d-i)))]

theorem sum_bern (d : ℕ) (p : ℕ → ℕ → ℝ) (S : Finset ℕ) (w : ℕ → ℝ) (z : ℝ) :
    bernValue d (fun i => ∑ j ∈ S, w j*p j i) z =
    ∑ j ∈ S, w j * bernValue d (p j) z := by
  simp only [bernValue,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem middle_index (hn : 9 ≤ n) : middle n ∈ indices n := by
  rw [mem_indices]
  unfold middle
  omega

theorem size_indices (n : ℕ) : (indices n).card = n := by
  rw [indices,Finset.card_erase_of_mem (by simp),Finset.card_range,Nat.add_sub_cancel]

theorem size_support (hn : 9 ≤ n) : (support n).card = n-1 := by
  rw [support,Finset.card_erase_of_mem (middle_index hn),size_indices]

def sides (n j : ℕ) := ((indices n).erase j).erase (middle n)

theorem size_sides (hn : 9 ≤ n) (hj : j ∈ support n) : (sides n j).card = n-3+1 := by
  obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hj
  rw [sides,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm,middle_index hn⟩),
    Finset.card_erase_of_mem hi,size_indices]
  omega

def column (n j : ℕ) (a b : ℝ) :=
  bernGap (n-3) (productCoeffs a (b-a) (sides n j).toList) (fun _ => 0) a (b-a)

theorem column_eq (hn : 9 ≤ n) (hj : j ∈ support n) (hab : a < b) (z : ℝ) :
    pointKernel n j (a+(b-a)*z) = bernValue (n-3+1) (column n j a b) z := by
  have he := bern_gap (n-3) (productCoeffs a (b-a) (sides n j).toList) (fun _ => 0)
    (a := a) (sub_pos.mpr hab) ((kernel_smooth n j).differentiable one_ne_zero)
    (W := fun _ => 0) (by
      intro r
      change productValue (sides n j) _ = _
      rw [product_cell,size_sides hn hj]) (by simp [bernValue]) z
  simpa only [pointKernel,column,mul_zero,sub_zero] using he

def majorantCoeffs (n : ℕ) (a b : ℝ) (i : ℕ) :=
  ∑ j ∈ support n, weight n j * |column n j a b i|

theorem majorant_upper (hn : 9 ≤ n) (hab : a < b) (hz : z ∈ Icc (0:ℝ) 1) :
    majorant n (a+(b-a)*z) ≤ bernValue (n-3+1) (majorantCoeffs n a b) z := by
  have e : majorant n (a+(b-a)*z) =
      ∑ j ∈ support n, weight n j * |pointKernel n j (a+(b-a)*z)| := by
    rw [support,Finset.sum_erase_eq_sub (middle_index hn)]
    simp [majorant,weight]
  rw [e]
  unfold majorantCoeffs
  rw [sum_bern _ (fun j i => |column n j a b i|)]
  refine Finset.sum_le_sum (fun j hj => ?_)
  rw [column_eq hn hj hab]
  exact mul_le_mul_of_nonneg_left (abs_bern _ _ hz)
    (mul_nonneg (alpha_bounds n j).1 (abs_nonneg _))

end Whitney.Maximum.Flow
