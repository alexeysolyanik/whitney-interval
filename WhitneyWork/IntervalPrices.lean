import WhitneyLean
import WhitneyWork.IntervalRadix

/-! Scale factors and the price of an unused primitive value. -/
open Set MeasureTheory Whitney.Kryakin
open scoped ENNReal Interval
noncomputable section
namespace Whitney.Maximum.Flow.Node
variable {n m k i : ℕ} {f : ℝ → ℝ} {x : ℝ}

theorem uniform (hn : 0 < n) (H : Normalized n f) (hx : x ∈ Icc (0:ℝ) n) :
    |f x| ≤ 1 := by
  have hex : ExcludesPeak n := by
    rcases le_or_gt n 14 with hu|hl
    · exact excludesPeak_through_fourteen hn hu
    · exact excludesPeak_of_kernel hl (kernelBound_lt_one hl)
  obtain ⟨t,ht,top⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ H.cont.abs
  apply le_trans (show |f x| ≤ |f t| from top hx)
  by_contra! h
  have he : f t ≠ 0 := by intro e;rw [e,abs_zero] at h;linarith
  let c := (f t)⁻¹
  have hc : |c| * |f t|=1 := by rw [← abs_mul,inv_mul_cancel₀ he,abs_one]
  have hc' : |c| ≤ 1 := le_trans (le_mul_of_one_le_right (abs_nonneg _) h.le) hc.le
  have hh : Normalized n (fun y => c*f y) := by
    refine ⟨⟨continuousOn_const.mul H.cont,?_⟩,?_⟩
    · intro j hj
      rw [intervalIntegral.integral_const_mul,H.vanish _ hj,mul_zero]
    · rw [modulus_const_mul,Real.eNorm_eq_ofReal_abs]
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hc') H.bound).trans
        (by rw [ENNReal.ofReal_one,mul_one])
  refine hex.no_max hh ?_ ht (inv_mul_cancel₀ he)
  intro y hy
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (top hy) (abs_nonneg _)).trans hc.le

def scale (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => scale m n * (m*(n+1))

def factors (m i : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 => factors m i n * ((m:ℤ)*(n+1)-i)

theorem scale_pos (hm : 0 < m) (n : ℕ) : 0 < scale m n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => rw [scale];positivity

theorem factors_cast (hm : 0 < m) (n i : ℕ) :
    (factors m i n : ℝ) = (scale m n : ℝ) * fullProduct n (i/m) := by
  simp only [full_range]
  induction n with
  | zero => simp [factors,scale]
  | succ n ih =>
    rw [scale,factors,Finset.prod_range_succ,Int.cast_mul,ih]
    push_cast
    field_simp

def value (m k : ℕ) (f : ℝ → ℝ) (i : ℕ) :=
  if i = 0 then f 0 else if i = 1 then f (k/m) else (m:ℝ)*prim f ((↑(i-2:ℕ):ℝ)/m)

theorem value_shift (m k : ℕ) (f : ℝ → ℝ) (i : ℕ) :
    value m k f (i+2) = (m:ℝ)*prim f (i/m) := by simp [value]

def price (n m i : ℕ) : ℕ :=
  if i < 2 then scale m n else (i-2)*(factors m (i-2) n).natAbs

theorem coord_mem (hm : 0 < m) (hi : i ≤ m*n) :
    (i:ℝ)/m ∈ Icc (0:ℝ) n := by
  exact ⟨by positivity,(div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr
    (by rw [mul_comm];exact_mod_cast hi)⟩

theorem price_bound (hn : 9 ≤ n) (hm : 0 < m) (hk : k ≤ m*n) (H : Normalized n f)
    (hi : i ≤ m*n+2) :
    (scale m n:ℝ)*|value m k f i| ≤ price n m i := by
  have hp : 0 < n := by omega
  rcases i with _|(_|i)
  · simpa [price,value] using mul_le_of_le_one_right
      (Nat.cast_nonneg (α := ℝ) (scale m n)) (uniform hp H (show (0:ℝ) ∈ Icc (0:ℝ) n from ⟨le_rfl,by positivity⟩))
  · simpa [price,value] using mul_le_of_le_one_right
      (Nat.cast_nonneg (α := ℝ) (scale m n)) (uniform hp H (coord_mem hm hk))
  · have hh := H.primitive_bound hp (coord_mem hm (show i ≤ m*n by omega))
    change (scale m n:ℝ)*|value m k f (i+2)| ≤ _
    rw [value_shift,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
      (Nat.cast_nonneg (α := ℝ) m)) (Nat.cast_nonneg (α := ℝ) (scale m n))).trans
    have eq : nodal n (i/m) = (i:ℝ)/m * fullProduct n (i/m) := by rw [nodal,full_range]
    rw [eq,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ i/m),
      ← mul_assoc (m:ℝ),mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    simp only [price,show ¬i+2<2 by omega,ite_false,show i+1+1-2=i by omega,Nat.cast_mul]
    have hv : ((factors m i n).natAbs:ℝ) = |(factors m i n:ℝ)| := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    rw [hv,factors_cast hm,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact le_of_eq (by ring)

end Whitney.Maximum.Flow.Node
