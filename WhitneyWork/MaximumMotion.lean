import WhitneyLean
import WhitneyWork.MaximumArea

/-! Differentiation of the moving mean interpolant in V7, §3. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Shift

variable {n j : ℕ} {f : ℝ → ℝ} {x y z : ℝ}

def h (n : ℕ) (z : ℝ) := 1-z/n
def nodeAt (n : ℕ) (z : ℝ) (i : ℕ) := z + h n z * i
def coord (n : ℕ) (x z : ℝ) := (x-z)/h n z
def P (n : ℕ) (f : ℝ → ℝ) (z : ℝ) := interpolant n (shiftedMass n f z (h n z))
def value (n : ℕ) (f : ℝ → ℝ) (x z : ℝ) :=
  (derivative (P n f z)).eval (coord n x z) / h n z
def rates (n : ℕ) (f : ℝ → ℝ) (z : ℝ) (i : ℕ) :=
  coeff n i * (h n i * f (nodeAt n z i))
def prices (n : ℕ) (f : ℝ → ℝ) (z : ℝ) (i : ℕ) :=
  h n i * (coeff n i * translated f z (h n z) (P n f z) i)

theorem speed (n : ℕ) (z : ℝ) : HasDerivAt (h n) (-(1/(n:ℝ))) z := by
  exact (((hasDerivAt_id' z).div_const (n:ℝ)).const_sub (1:ℝ))

theorem safe (hn : 250 ≤ n) (hz : z ∈ Icc (0:ℝ) (1/2)) :
    249/250 ≤ h n z ∧ h n z ≤ 1 := by
  have hn' : 250 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : z/n ≤ 1/250 := (div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by linarith [hz.2])
  exact ⟨by unfold h;linarith,sub_le_self _ (div_nonneg hz.1 (Nat.cast_nonneg _))⟩

theorem node_safe (hj : j ≤ n) : 0 ≤ h n j ∧ h n j ≤ 1 :=
  ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)),
    sub_le_self _ (by positivity)⟩

theorem mass_speed (H : ZeroMeans n f) (hn : 250 ≤ n) (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hj : j ≤ n) :
    HasDerivAt (fun r => shiftedMass n f r (h n r) j) (rates n f z j) z := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rcases hj.eq_or_lt with rfl|hj
  · have he (r : ℝ) : r + h j r*j = (j:ℝ) := by
      unfold h; field_simp; ring
    simp only [shiftedMass,rates,nodeAt,he,show h j j = 0 by unfold h; rw [div_self hn0.ne'];ring,
      zero_mul,mul_zero]
    exact hasDerivAt_const _ _
  have hx : nodeAt n z j ∈ Ioo (0:ℝ) n := by
    have hh := (safe hn (Ioo_subset_Icc_self hz)).1
    have hp : 0 < h n z := by linarith
    have he : z+h n z*n=(n:ℝ) := by unfold h; field_simp;ring
    unfold nodeAt
    refine ⟨add_pos_of_pos_of_nonneg hz.1 (by positivity),?_⟩
    linarith only [he,mul_lt_mul_of_pos_left (show (j:ℝ)<n by exact_mod_cast hj) hp]
  have hs : HasDerivAt (fun r => nodeAt n r j) (h n j) z := by
    convert (hasDerivAt_id' z).fun_add ((speed n z).mul_const (j:ℝ)) using 1
    · rfl
    · unfold h; ring
  unfold rates
  rw [mul_comm (h n j)]
  exact ((H.prim_diff hx).comp z hs |>.const_mul (coeff n j))

theorem at_node (g : ℕ → ℝ) (hj : j ≤ n) :
    (interpolant n (fun i => coeff n i * g i)).eval (j:ℝ) = g j := by
  rw [interpolant_eval, Finset.sum_eq_single_of_mem j
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [mul_right_comm, factor_diagonal hj, one_mul]
  · intro i _ hi
    rw [factor_zero hj (Ne.symm hi), mul_zero]

theorem velocity_identity (hn : 250 ≤ n) (f : ℝ → ℝ) (z : ℝ) :
    interpolant n (prices n f z) =
    interpolant n (rates n f z) - C (h n z)⁻¹ * ((1-C (1/(n:ℝ))*X) * derivative (P n f z)) := by
  let S := (Finset.range (n+1)).image (fun j : ℕ => (j:ℝ))
  have hs : S.card = n+1 := by
    unfold S
    rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]
  have hd : (derivative (P n f z)).natDegree ≤ n-1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right
      (natDegree_le_of_degree_le (interpolant_degree n _)) _)
  have he : (1-C (1/(n:ℝ))*X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have ht : (C (h n z)⁻¹ * ((1-C (1/(n:ℝ))*X) * derivative (P n f z))).natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ((Nat.add_le_add he hd).trans (by omega)))
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq S
  · rw [hs]
    exact (interpolant_degree _ _).trans_lt (WithBot.coe_lt_coe.mpr (by simp))
  · rw [hs]
    exact (degree_sub_le _ _).trans_lt ((max_le (interpolant_degree _ _)
      (degree_le_of_natDegree_le ht)).trans_lt (WithBot.coe_lt_coe.mpr (by simp)))
  intro u hu
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hp : prices n f z = fun i => coeff n i *
      (h n i * translated f z (h n z) (P n f z) i) := by
    funext j; unfold prices;ring
  rw [hp,at_node _ hi',eval_sub]
  unfold rates
  rw [at_node _ hi']
  simp only [eval_mul,eval_C,eval_sub,eval_one,eval_X,translated,nodeAt]
  unfold h
  ring


theorem price_bound (H : Normalized n f) (hn : 250 ≤ n) (hz : z ∈ Icc (0:ℝ) (1/2))
    (hj : j ≤ n) :
    |prices n f z j| ≤ h n j * Kryakin.alpha n j := by
  obtain ⟨hp,_,hg⟩ := shifted_grid (by omega : 15 ≤ n) hz.1 hz.2
  let g := translated f z (h n z) (P n f z)
  have G : Normalized n g := H.translated_grid hp hg
  have he := G.row_eq zero_lt_one le_rfl hj
  have ha : (∑ i ∈ Finset.range (n+1), mass n g 1 i / ((i:ℝ)-j)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [G.mass_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), zero_div]
  rw [ha,G.mass_one hj,mul_zero,add_zero,add_zero,one_mul,one_mul,mul_one] at he
  rw [prices,abs_mul,abs_of_nonneg (node_safe hj).1]
  refine mul_le_mul_of_nonneg_left ?_ (node_safe hj).1
  change |coeff n j * g j| ≤ _
  rw [← he]
  exact G.fixed_alpha (origin_fits zero_lt_one le_rfl hj)

theorem eval_speed (n : ℕ) (g : ℕ → ℝ) (v : ℝ) :
    (derivative (interpolant n g)).eval v =
    ∑ i ∈ Finset.range (n+1), g i * (derivative (basisFactor n i)).eval v := by
  simp only [interpolant,derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C]

theorem eval_second (n : ℕ) (g : ℕ → ℝ) (v : ℝ) :
    (derivative (derivative (interpolant n g))).eval v =
    ∑ i ∈ Finset.range (n+1), g i * (derivative (derivative (basisFactor n i))).eval v := by
  simp only [interpolant,derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C]

theorem coord_speed (x : ℝ) (hp : h n z ≠ 0) : HasDerivAt (coord n x)
    ((coord n x z / n-1)/h n z) z := by
  convert ((hasDerivAt_id' z).const_sub x).div (speed n z) hp using 1
  · rfl
  · unfold coord
    field_simp
    ring

theorem poly_speed (H : ZeroMeans n f) (hn : 250 ≤ n) (hz : z ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    HasDerivAt (fun r => (derivative (P n f r)).eval (coord n x r))
      ((derivative (interpolant n (rates n f z))).eval (coord n x z) +
        (derivative (derivative (P n f z))).eval (coord n x z) *
          ((coord n x z / n-1)/h n z)) z := by
  have hp : h n z ≠ 0 := by linarith [(safe hn (Ioo_subset_Icc_self hz)).1]
  unfold P
  simp only [eval_second,eval_speed,Finset.sum_mul,← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum (A := fun i r => shiftedMass n f r (h n r) i *
    (derivative (basisFactor n i)).eval (coord n x r)) ?_
  intro i hi
  have h₀ := mass_speed H hn hz (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have h₁ := ((derivative (basisFactor n i)).hasDerivAt (coord n x z)).comp z (coord_speed x hp)
  rw [mul_assoc (shiftedMass n f z (h n z) i)]
  exact h₀.fun_mul h₁

def speedAt (n : ℕ) (f : ℝ → ℝ) (x z : ℝ) :=
  (derivative (interpolant n (prices n f z))).eval (coord n x z) / h n z

theorem value_speed (H : ZeroMeans n f) (hn : 250 ≤ n) (hz : z ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    HasDerivAt (value n f x) (speedAt n f x z) z := by
  have hp : h n z ≠ 0 := by linarith [(safe hn (Ioo_subset_Icc_self hz)).1]
  convert (poly_speed H hn hz x).div (speed n z) hp using 1
  · rfl
  · rw [speedAt,velocity_identity hn f z]
    simp only [map_sub,derivative_C,derivative_mul,derivative_X,
      derivative_one,eval_sub,eval_add,eval_mul,eval_one,eval_C,eval_X,eval_zero]
    field_simp
    ring

theorem value_zero (H : ZeroMeans n f) (x : ℝ) : value n f x 0 = 0 := by
  have he : P n f 0 = 0 := by
    unfold P interpolant
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [shiftedMass,h,prim,H.vanish i hi']
  simp [value,he]

set_option maxHeartbeats 850000 in
theorem value_cont (H : ZeroMeans n f) (hn : 250 ≤ n) (x : ℝ) :
    ContinuousOn (value n f x) (Icc (0:ℝ) (1/2)) := by
  have hp : ∀ z ∈ Icc (0:ℝ) (1/2), h n z ≠ 0 := fun z hz => by linarith [(safe hn hz).1]
  have hc : ContinuousOn (h n) (Icc (0:ℝ) (1/2)) := by unfold h;fun_prop
  have hv : ContinuousOn (coord n x) (Icc (0:ℝ) (1/2)) :=
    (continuousOn_const.sub continuousOn_id).div hc hp
  unfold value P
  simp only [eval_speed]
  apply ContinuousOn.div _ hc hp
  apply continuousOn_finsetSum
  intro i hi
  unfold shiftedMass
  refine ContinuousOn.mul (continuousOn_const.mul (H.prim_continuous.comp
    (continuousOn_id.add (hc.mul continuousOn_const)) ?_))
    ((derivative (basisFactor n i)).continuous.comp_continuousOn hv)
  intro z hz
  have hg := (shifted_grid (by omega : 15 ≤ n) hz.1 hz.2).2.2
  exact hg ⟨Nat.cast_nonneg i,by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)⟩

end Shift
end Whitney.Maximum
