import WhitneyLean
import WhitneyWork.IntervalLoss

/-! The two polynomial values in the moving comparison on one subinterval. -/
open Set Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

open Shift
variable {n j d : ℕ} {a b z t u : ℝ} {p q : ℕ → ℝ}

theorem sub_value (d : ℕ) (p q : ℕ → ℝ) (z : ℝ) :
    bernValue d (fun i => p i - q i) z = bernValue d p z - bernValue d q z := by
  simp only [bernValue,sub_mul,Finset.sum_sub_distrib]

theorem add_value (d : ℕ) (p q : ℕ → ℝ) (z : ℝ) :
    bernValue d (fun i => p i + q i) z = bernValue d p z + bernValue d q z := by
  simp only [bernValue,add_mul,Finset.sum_add_distrib]

theorem div_value (d : ℕ) (p : ℕ → ℝ) (c z : ℝ) :
    bernValue d (fun i => p i/c) z = bernValue d p z/c := by
  simp only [bernValue,div_mul_eq_mul_div,Finset.sum_div]

def omitCoeffs (n j : ℕ) (a b : ℝ) :=
  productCoeffs a (b-a) ((indices n).erase j).toList

def numeratorCol (n j : ℕ) (a b : ℝ) :=
  bernLinear (n-1) (omitCoeffs n j a b) a b

def fullCoeffs (n : ℕ) (a b : ℝ) :=
  productCoeffs a (b-a) (indices n).toList

def slopeCoeffs (n : ℕ) (a b : ℝ) (i : ℕ) :=
  fullCoeffs n a b i -
    ∑ j ∈ indices n, budget n j / (j:ℝ) * numeratorCol n j a b i

def liftedPhi (n : ℕ) (a b : ℝ) :=
  bernLinear (n-1) (omitCoeffs n (middle n) a b) 1 1

theorem col_repr (hj : j ∈ indices n) (a b z : ℝ) :
    bernValue (n-1) (omitCoeffs n j a b) z = omitted n j (a+(b-a)*z) := by
  change _ = productValue ((indices n).erase j) _
  rw [product_cell,Finset.card_erase_of_mem hj,size_indices,omitCoeffs]

theorem column_times (hn : 9 ≤ n) (hj : j ∈ indices n) (a b z : ℝ) :
    bernValue n (numeratorCol n j a b) z = (a+(b-a)*z)*omitted n j (a+(b-a)*z) := by
  have he := bern_linear (n-1) (omitCoeffs n j a b) a b z
  rw [show n-1+1=n by omega,col_repr hj,show a*(1-z)+b*z=a+(b-a)*z by ring] at he
  exact he

theorem lift_phi (hn : 9 ≤ n) (a b z : ℝ) :
    bernValue n (liftedPhi n a b) z = phi n (a+(b-a)*z) := by
  have he := bern_linear (n-1) (omitCoeffs n (middle n) a b) 1 1 z
  rw [show n-1+1=n by omega,col_repr (middle_index hn),one_mul,one_mul,sub_add_cancel,one_mul] at he
  exact he

theorem slope_repr (hn : 9 ≤ n) (a b z : ℝ) :
    bernValue n (slopeCoeffs n a b) z = slopePoly n (a+(b-a)*z) := by
  have hf : fullProduct n (a+(b-a)*z) = bernValue n (fullCoeffs n a b) z := by
    change productValue (indices n) _ = _
    rw [product_cell,size_indices,fullCoeffs]
  unfold slopeCoeffs slopePoly
  rw [sub_value,sum_bern _ (fun j => numeratorCol n j a b),interpolant_formula,first_budget hn,
    mul_one,hf]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [column_times hn hj]

def diffSlope (n : ℕ) (a b u : ℝ) (i : ℕ) :=
  slopeCoeffs n (a+h n a*u) (b+h n b*u) i - slopeCoeffs n a b i

theorem diffSlope_repr (hn : 9 ≤ n) (hab : a < b) (t u : ℝ) :
    bernValue n (diffSlope n a b u) (localZ a b t) =
       slopePoly n (t+h n t*u) - slopePoly n t := by
  unfold diffSlope
  rw [sub_value,slope_repr hn,slope_repr hn,localZ_eq hab]
  congr 2
  have he := localZ_eq hab t
  unfold h
  linear_combination (1-u/n)*he

theorem quotient_le {v A B x : ℝ} (ha : 0 < A) (hx : A ≤ x) (hb : x ≤ B) :
    v/x ≤ max (v/B) (v/A) := by
  rcases le_total 0 v with hv|hv
  · exact le_max_of_le_right (div_le_div_of_nonneg_left hv ha hx)
  · apply le_max_of_le_left
    have hh := div_le_div_of_nonneg_left (neg_nonneg.mpr hv) (ha.trans_le hx) hb
    simpa only [neg_div,neg_le_neg_iff] using hh

end Whitney.Maximum.Flow
