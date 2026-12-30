import WhitneyLean
import WhitneyWork.KryakinInside

/-!
The internal estimate (9.2). We use the displaced grid from KryakinInside.
For n ≥ 4, s ≤ 1/5 suffices to replace 8/15 by 1/2 on that grid.
-/

open Set Whitney.Kryakin
noncomputable section
namespace Whitney.Sendov

variable {n : ℕ} {f : ℝ → ℝ}

theorem displaced_half (H : Normalized n f) (hn : 4 ≤ n)
    {s : ℝ} (hs : 0 ≤ s) (hs' : ((n:ℝ)+1)*s ≤ 1) (j : ℕ) (hj : j ≤ n) :
    |coeff n j * prim f (n*s+j*(1-s))| ≤ 1/2*(1-s) := by
  let m := n-j
  let u := (m:ℝ)*s
  have he : m+j=n := Nat.sub_add_cancel hj
  have hh : (m:ℝ)+j=n := by exact_mod_cast he
  have h3 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : s ≤ 1/5 := by nlinarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : (j:ℝ)+u ≤ n := by
    unfold u
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) m) (show s ≤ 1 by linarith)]
  have hu' : u ≤ 1 := by
    unfold u
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hs]
  rw [abs_mul, coeff_abs, show (n:ℝ)*s+j*(1-s) = j+u by unfold u; rw [← hh]; ring]
  refine (H.weighted_prim (by omega) he hu hu' hv).trans ?_
  rcases le_total m j with hjm|hjm
  · have hb : ((m:ℝ)+j)*u ≤ m*(1-s) := by
      unfold u
      rw [hh]
      linarith only [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) m)]
    exact (short_side_product hjm (by omega) hu hu' (by linarith) (by linarith) hb).trans
      (by linarith)
  · by_cases hz : j = 0
    · have hpos : 0 < m := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hpos
      rw [hz, hk, block_split 1 k]
      have h0 : block 0 0 u = 1 := by simp [block]
      have h1 : block 0 1 (-u) = 1-u := by simp [block, sub_eq_add_neg]
      rw [h0, h1, mul_one, ← mul_assoc]
      have h2 := mul_le_of_le_one_right (mul_nonneg hu (sub_nonneg.mpr hu'))
        (block_drop 1 k hu hu')
      nlinarith [sq_nonneg (2*u-1)]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjm
      rw [hk, block_split j k, ← mul_assoc, mul_assoc u (block 0 j u)]
      have h2 := mul_nonneg (block_nonneg 0 j (by linarith : -1 ≤ u))
        (block_nonneg 0 j (by linarith : -1 ≤ -u))
      refine (mul_le_of_le_one_right (mul_nonneg hu h2) (block_drop j k hu hu')).trans ?_
      refine (mul_le_mul_of_nonneg_left (block_pair_drop (by omega : 0 < j) hu hu') hu).trans ?_
      have hc : u*(1-u^2) ≤ 2/5 := by
        by_cases hl : u ≤ 2/5
        · nlinarith [pow_nonneg hu 3]
        · nlinarith [mul_nonneg (sq_nonneg (5*u-3)) (show 0 ≤ 5*u+6 by positivity)]
      linarith

theorem cell_price (H : Normalized n f) (hn : 4 ≤ n) {i : ℕ}
    (hi : 0 < i) (hi' : i < n) {w : ℝ} (hw : 0 ≤ w)
    (hb : ((n:ℝ)+1)*w ≤ n-(i:ℝ)) : (n:ℝ) * |f (i+w)| ≤ 1 + harmonicSum (n-1) := by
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
  have h3 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have G : Fits n i (i+w) (1-s) := by
    refine ⟨hi'.le, by nlinarith, ?_, ?_⟩
    · rw [hz]; positivity
    · rw [hz]; linarith
  have hh := H.node_row (B := 1/2) G (by rw [hz]; exact displaced_half H hn hs hs')
  have hsum : max (harmonicSum i) (harmonicSum (n-i)) ≤ harmonicSum (n-1) :=
    max_le (harmonic_mono (by omega)) (harmonic_mono (by omega))
  have hchoose : (n:ℝ) ≤ n.choose i := by exact_mod_cast choose_inside hi hi'
  linarith only [hh, hsum, mul_le_mul_of_nonneg_right hchoose (abs_nonneg (f (i+w)))]

theorem middle_price (hn : 4 ≤ n) (H : Normalized n f) {x : ℝ}
    (hx : 1 ≤ x) (hx' : x ≤ (n:ℝ)-1) : (n:ℝ) * |f x| ≤ 1 + harmonicSum (n-1) := by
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
    exact cell_price H hn hi hi' hw hl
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
  have hb := cell_price H.reflect hn (by unfold j; omega : 0 < j) (by unfold j; omega)
    hw' (by linarith)
  rwa [show (n:ℝ)-(j+(1-w)) = x by linarith] at hb

theorem harmonic_five (hn : 5 ≤ n) :
    1 + harmonicSum (n-1) ≤ 37/60 * (n:ℝ) := by
  induction hn with
  | refl => norm_num [harmonicSum,Finset.sum_range_succ]
  | @step n hn ih =>
    rw [Nat.succ_sub_one,Nat.cast_succ]
    have hstep := harmonic_succ (n-1)
    have hpos : 1 ≤ n := le_trans (by decide : 1 ≤ 5) hn
    rw [Nat.sub_add_cancel hpos,Nat.cast_sub hpos,Nat.cast_one,
      sub_add_cancel] at hstep
    have hh : (1:ℝ)/n ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    linarith

theorem middle_scaled {N : ℕ} (hn : 3 ≤ N) (H : Normalized (N+1) f)
    (y : ℝ) (hy : y ∈ Icc ((N:ℝ)/(N+1)) (N/2)) :
    |f (((N:ℝ)+1)*(y/N))| ≤ if N = 3 then (17:ℝ)/24 else 37/60 := by
  have hn' : 3 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have hl := (div_le_iff₀ (by positivity : 0 < (N:ℝ)+1)).mp hy.1
  have hu := hy.2
  have he := middle_price (by omega) H (x := ((N:ℝ)+1)*(y/N))
    (by rw [← mul_div_assoc,le_div_iff₀ hp]; linarith)
    (by rw [← mul_div_assoc,div_le_iff₀ hp,Nat.cast_succ]; nlinarith)
  by_cases h : N = 3
  · subst N
    norm_num [harmonicSum,Finset.sum_range_succ] at he ⊢
    linarith
  · simp only [h, ↓reduceIte]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (↑(N+1:ℕ):ℝ))
    rw [mul_comm _ (37/60:ℝ)]
    exact he.trans (harmonic_five (by omega))

end Whitney.Sendov
