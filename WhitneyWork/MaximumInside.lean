import WhitneyLean
import WhitneyWork.MaximumPrices

open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

namespace Inner

variable {n j i a : ℕ} {f : ℝ → ℝ} {s : ℝ}

theorem cap_ge (n j : ℕ) {k : ℕ} (h : a < k) : price n j a ≤ cap n j k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [cap]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · exact e ▸ le_max_left _ _
    · exact (ih e).trans (le_max_right _ _)

theorem block_mono {u v : ℝ} (k : ℕ) (hu : -1 ≤ u) (hv : u ≤ v) :
    block 0 k u ≤ block 0 k v := by
  unfold block
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · simp only [Nat.cast_zero,zero_add]
    have h : (-1:ℝ) ≤ u/((i:ℝ)+1) := (le_div_iff₀ (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) i])
    linarith
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right hv (by positivity))

theorem qBlock_cast (k : ℕ) (v : ℚ) : (qBlock k v:ℝ) = block 0 k v := by
  simp [qBlock,block,Rat.cast_prod]

theorem bin_mem (hs : 0 ≤ s) (hs' : ((n:ℝ)+1)*s ≤ 1) :
    ∃ a : ℕ, a < 8 ∧ (a:ℝ) ≤ 8*((n:ℝ)+1)*s ∧ 8*((n:ℝ)+1)*s ≤ (a:ℝ)+1 := by
  let t := 8*((n:ℝ)+1)*s
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 8 := by unfold t; linarith
  by_cases h : 7 ≤ t
  · exact ⟨7,by decide,by norm_num;exact h,by norm_num;exact ht'⟩
  have hf := Nat.floor_le ht
  have hn : ⌊t⌋₊ < 8 := by
    have hu : (⌊t⌋₊:ℝ) < 8 := by linarith
    exact_mod_cast hu
  exact ⟨_,hn,hf,(Nat.lt_floor_add_one t).le⟩

theorem displaced_cap (H : Normalized n f) (hn : 9 ≤ n)
    (hs : 0 ≤ s) (hs' : ((n:ℝ)+1)*s ≤ 1) (j : ℕ) (hj : j ≤ n) :
    |coeff n j * prim f (n*s+j*(1-s))| ≤ (cap n j 8:ℝ)*(1-s) := by
  let m := n-j
  let u := (m:ℝ)*s
  have he : m+j=n := Nat.sub_add_cancel hj
  have hh : (m:ℝ)+j=n := by exact_mod_cast he
  have h9 : (9:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : (j:ℝ)+u ≤ n := by
    unfold u
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (show 0 ≤ 1-s by nlinarith)]
  have hu' : u ≤ 1 := by
    unfold u
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hs]
  rw [abs_mul, coeff_abs, show (n:ℝ)*s+j*(1-s) = j+u by unfold u; rw [← hh]; ring]
  refine (H.weighted_prim (by omega) he hu hu' hv).trans ?_
  obtain ⟨a,ha,hl,hr⟩ := bin_mem hs hs'
  have hl' : (point n j a:ℝ) ≤ u := by
    simp only [point,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,
      Rat.cast_add,Rat.cast_one]
    rw [div_le_iff₀ (by positivity)]
    unfold u m
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (n-j))]
  have hr' : u ≤ (point n j (a+1):ℝ) := by
    simp only [point,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,
      Rat.cast_add,Rat.cast_one,Nat.cast_add,Nat.cast_one]
    rw [le_div_iff₀ (by positivity)]
    unfold u m
    linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (n-j))]
  have hb : u * block 0 j u * block 0 m (-u) ≤
      (point n j (a+1):ℝ) * (qBlock j (point n j (a+1)):ℝ) * (qBlock m (-point n j a):ℝ) := by
    rw [qBlock_cast,qBlock_cast,Rat.cast_neg]
    refine mul_le_mul (mul_le_mul hr' (block_mono j (by linarith) hr')
      (block_nonneg _ _ (by linarith)) (hu.trans hr')) (block_mono m (by linarith)
      (neg_le_neg hl')) (block_nonneg _ _ (by linarith)) ?_
    exact mul_nonneg (hu.trans hr') (block_nonneg _ _ (by linarith))
  have hs0 : 0 ≤ 1-s := by nlinarith
  refine hb.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (cap_ge n j ha)) hs0))
  simp only [price,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_add,Rat.cast_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < (n:ℝ)), mul_assoc, mul_assoc]
  have hnon := (mul_nonneg (mul_nonneg hu (block_nonneg 0 j (by linarith : -1 ≤ u)))
    (block_nonneg 0 m (by linarith : -1 ≤ -u))).trans hb
  exact (by convert mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ (n+1)*(1-s) by linarith) hnon using 1 <;> ring)


theorem qH_cast (k : ℕ) : (qH k:ℝ) = harmonicSum k := by
  simp [qH,harmonicSum,Rat.cast_sum]

theorem precise_row (H : Normalized n f) {p h : ℝ} (G : Fits n i p h)
    (hb : ∀ j ≤ n, |coeff n j * prim f (p-i*h+j*h)| ≤ (cap n j 8:ℝ)*h) :
    (n.choose i : ℝ)*|f p| ≤ (cost n i:ℝ) := by
  let u := ∑ j ∈ Finset.range (n+1), coeff n j * prim f (p-i*h+j*h) / ((j:ℝ)-i)
  have ht : |u| ≤ (∑ j ∈ Finset.range (n+1), (cap n j 8:ℝ) / |(j:ℝ)-i|)*h := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [abs_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hb j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (abs_nonneg _)
  have h0 := hb i G.index
  rw [sub_add_cancel] at h0
  have hd := mul_le_mul_of_nonneg_left h0 (abs_nonneg (harmonicSum (n-i)-harmonicSum i))
  rw [← abs_mul] at hd
  have hf := mul_le_mul_of_nonneg_left (H.fixed_bound G) G.pos.le
  rw [mul_one, ← abs_of_pos G.pos, ← abs_mul, abs_of_pos G.pos] at hf
  have hm := node_identity H.toZeroMeans G
  have hr : h*coeff n i*f p = h*fixed n f i p h - u -
      (harmonicSum (n-i)-harmonicSum i)*(coeff n i*prim f p) := by
    unfold u
    linarith only [hm]
  have hw := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hf ht)) hd)
  rw [← hr, abs_mul, abs_mul, abs_of_pos G.pos, coeff_abs, mul_assoc] at hw
  apply le_of_mul_le_mul_left _ G.pos
  simp only [cost,Rat.cast_add,Rat.cast_mul,Rat.cast_abs,Rat.cast_sub,
    Rat.cast_sum,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,qH_cast]
  linarith only [hw]

theorem harmonic_total (hn : 17 ≤ n) :
    1+16/15 * harmonicSum (n-1) ≤ 7/25 * (n:ℝ) := by
  induction hn with
  | refl => norm_num [harmonicSum, Finset.sum_range_succ]
  | @step n hn ih =>
    rw [Nat.succ_sub_one, Nat.cast_succ]
    have hstep := harmonic_succ (n-1)
    rw [Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 17) hn), Nat.cast_sub (le_trans (by decide : 1 ≤ 17) hn),
      Nat.cast_one, sub_add_cancel] at hstep
    rw [hstep]
    have hh : (1:ℝ)/n ≤ 1/17 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    linarith

theorem cell (H : Normalized n f) (hn : 9 ≤ n) {i : ℕ}
    (hi : 0 < i) (hi' : i < n) {w : ℝ} (hw : 0 ≤ w)
    (hb : ((n:ℝ)+1)*w ≤ n-(i:ℝ)) : |f (i+w)| ≤ 7/25 := by
  let s := w/((n:ℝ)-i)
  have hp : (0:ℝ) < n-(i:ℝ) := sub_pos.mpr (by exact_mod_cast hi')
  have hs : 0 ≤ s := div_nonneg hw hp.le
  have hs' : ((n:ℝ)+1)*s ≤ 1 := by
    unfold s
    rw [← mul_div_assoc, div_le_one hp]
    exact hb
  have hz : (i:ℝ)+w-i*(1-s) = n*s := by
    have hu : ((n:ℝ)-i)*s = w := mul_div_cancel₀ _ hp.ne'
    linarith
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have G : Fits n i (i+w) (1-s) := by
    refine ⟨hi'.le, by nlinarith, ?_, ?_⟩
    · rw [hz]; positivity
    · rw [hz]; linarith
  have hchoose : (n:ℝ) ≤ n.choose i := by exact_mod_cast choose_inside hi hi'
  rcases le_or_gt n 16 with hu|hu
  · have hh := precise_row H G (by rw [hz]; exact displaced_cap H hn hs hs')
    have hc : (cost n i:ℝ) ≤ 7/25 * (n.choose i:ℝ) := by
      have ht := (Rat.cast_le (K := ℝ)).mpr (finite_cost hn hu hi hi')
      norm_num only [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] at ht
      exact ht
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (n.choose i:ℝ))
    linarith only [hh,hc]
  have hh := H.node_row (B := 8/15) G (by rw [hz]; exact H.displaced (by omega) hs hs')
  have hsum : max (harmonicSum i) (harmonicSum (n-i)) ≤ harmonicSum (n-1) :=
    max_le (harmonic_mono (by omega)) (harmonic_mono (by omega))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  linarith only [hh,hsum,harmonic_total hu,mul_le_mul_of_nonneg_right hchoose (abs_nonneg (f (i+w)))]

end Inner

/-- Uniform interior estimate for the mean interpolation residual. -/
theorem inside {n : ℕ} {f : ℝ → ℝ} (hn : 9 ≤ n) (H : Normalized n f) {x : ℝ}
    (hx : 1 ≤ x) (hx' : x ≤ (n:ℝ)-1) : |f x| ≤ 7/25 := by
  let i := ⌊x⌋₊
  let w := x-(i:ℝ)
  have he : x = (i:ℝ)+w := by unfold w; ring
  have hw : 0 ≤ w := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hi : 0 < i := by
    have hu : x < (i:ℝ)+1 := Nat.lt_floor_add_one _
    by_contra! h
    have hz : i = 0 := by omega
    rw [hz, Nat.cast_zero] at hu
    linarith
  have hi' : i < n := by
    have h : (i:ℝ) < n := by linarith
    exact_mod_cast h
  by_cases hl : ((n:ℝ)+1)*w ≤ n-(i:ℝ)
  · rw [he]
    exact Inner.cell H hn hi hi' hw hl
  let j := n-i-1
  have hi1 : i+1 < n := by
    by_contra! hc
    have hi2 : i+1 = n := by omega
    have hc' : (i:ℝ)+1 = n := by exact_mod_cast hi2
    have hw0 : w = 0 := by linarith
    rw [hw0] at hl
    linarith
  have hj : (j:ℝ) = n-(i:ℝ)-1 := by
    unfold j
    rw [Nat.cast_sub (by omega : 1 ≤ n-i), Nat.cast_sub hi'.le, Nat.cast_one]
  have hw' : 0 ≤ 1-w := by
    have h : x < (i:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hb := Inner.cell H.reflect hn (by unfold j; omega : 0 < j) (by unfold j; omega)
    hw' (by linarith)
  rwa [show (n:ℝ)-(j+(1-w)) = x by linarith] at hb

end Whitney.Maximum
