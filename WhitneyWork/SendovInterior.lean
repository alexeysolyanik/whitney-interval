import WhitneyLean

/-!
The interval between the first and last interior nodes.
B is the positive majorant with all the weights equal to one.
-/
open Set Finset
noncomputable section
namespace Whitney.Sendov

def nodalProduct (n : ℕ) (y : ℝ) :=
  (∏ j ∈ range (n+1), |y-(j:ℝ)|) / (n.factorial:ℝ)

def envelope (n : ℕ) (b : ℕ → ℝ) (y : ℝ) :=
  (∑ i ∈ range (n+1), b i * ∏ j ∈ (range (n+1)).erase i, |y-(j:ℝ)|) / (n.factorial:ℝ)

def B (n : ℕ) (y : ℝ) := envelope n (fun _ => 1) y

variable {n : ℕ} {y : ℝ}

theorem product_right (n : ℕ) (y : ℝ) :
    (n+1:ℝ)*nodalProduct (n+1) y = |y-(n+1:ℝ)| * nodalProduct n y := by
  unfold nodalProduct
  rw [prod_range_succ, Nat.factorial_succ]
  push_cast
  field_simp

theorem product_left (n : ℕ) (y : ℝ) :
    (n+1:ℝ)*nodalProduct (n+1) y = |y| * nodalProduct n (y-1) := by
  unfold nodalProduct
  rw [prod_range_succ', Nat.factorial_succ]
  simp only [Nat.cast_zero,sub_zero,Nat.cast_succ,Nat.cast_mul]
  simp_rw [show ∀ j : ℕ, y-(j+1:ℝ) = y-1-j by intro j;ring]
  field_simp

theorem product_interior (hn : 1 ≤ n) (hy : y ∈ Icc (0:ℝ) n) :
    (1+y)*nodalProduct n y ≤ y := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl,hu⟩ := hy
    rw [Nat.cast_succ] at hu
    have hp : (0:ℝ) < n+1 := by positivity
    apply le_of_mul_le_mul_left _ hp
    rw [mul_left_comm]
    by_cases h : y ≤ 1
    · rw [product_right,abs_of_nonpos (by linarith : y-((n:ℝ)+1) ≤ 0)]
      by_cases he : n = 0
      · subst n
        simp [nodalProduct,abs_of_nonneg hl]
        nlinarith only [mul_nonneg (sq_nonneg y) hl]
      have h' := ih (by omega) ⟨hl,h.trans (Nat.one_le_cast.mpr (by omega))⟩
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ -(y-((n:ℝ)+1)))).trans
        (mul_le_mul_of_nonneg_right (by linarith) hl)
    · rw [product_left,abs_of_nonneg hl]
      have hn' : 1 ≤ n := by
        by_contra! h0
        have he : n = 0 := by omega
        subst n
        norm_num at hu
        exact h hu
      have ht := ih hn' (y := y-1) ⟨by linarith, by linarith⟩
      rw [show (1:ℝ)+(y-1) = y by ring] at ht
      exact (mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 1+y)).trans
        (by nlinarith only [mul_le_mul_of_nonneg_right hu hl])

theorem B_reflect (n : ℕ) (y : ℝ) : B n (n-y) = B n y := by
  simp only [B,envelope,one_mul]
  congr 1
  rw [← sum_range_reflect (fun i => ∏ j ∈ (range (n+1)).erase i, |y-(j:ℝ)|)]
  refine sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  refine prod_bij (fun j _ => n-j) ?_ ?_ ?_ ?_
  · simp only [mem_erase,Finset.mem_range]
    omega
  · simp only [mem_erase,Finset.mem_range]
    omega
  · intro j hj
    simp only [mem_erase,Finset.mem_range] at hj
    refine ⟨n-j,?_,by omega⟩
    simp only [mem_erase,Finset.mem_range]
    omega
  · intro j hj
    simp only [mem_erase,Finset.mem_range] at hj
    rw [Nat.cast_sub (by omega : j ≤ n),← abs_neg (y-((n:ℝ)-j))]
    congr 1
    ring

theorem B_step (n : ℕ) (y : ℝ) :
    (n+1:ℝ)*B (n+1) y = |y-(n+1:ℝ)| * B n y + nodalProduct n y := by
  simp only [B,envelope,one_mul,nodalProduct]
  rw [sum_range_succ, Nat.factorial_succ]
  have h : (∑ i ∈ range (n+1), ∏ j ∈ (range (n+1+1)).erase i, |y-(j:ℝ)|) =
      |y-(n+1:ℝ)| * (∑ i ∈ range (n+1), ∏ j ∈ (range (n+1)).erase i, |y-(j:ℝ)|) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have he : n+1 ≠ i := (Finset.mem_range.mp hi).ne'
    rw [range_add_one,erase_insert_of_ne he,prod_insert (by simp)]
    push_cast
    rfl
  rw [h,(show Finset.range (n+1+1) = insert (n+1) (Finset.range (n+1)) from range_add_one),erase_insert (by simp)]
  push_cast
  field_simp

theorem B_three (hy : y ∈ Icc (1:ℝ) 2) : B 3 y ≤ 1/2 := by
  obtain ⟨hl,hu⟩ := hy
  norm_num [B,envelope,show range (3+1) = {0,1,2,3} by decide,
    erase_insert_of_ne,Nat.factorial,abs_of_nonneg (by linarith : 0 ≤ y),
    abs_of_nonneg (by linarith : 0 ≤ y-1),abs_of_nonpos (by linarith : y-2 ≤ 0),
    abs_of_nonpos (by linarith : y-3 ≤ 0)]
  nlinarith [sq_nonneg (y-3/2)]

theorem B_interior (hn : 3 ≤ n) (hy : y ∈ Icc (1:ℝ) (n-1)) :
    (n:ℝ) * B n y ≤ 3/2 := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 2
    · subst n
      norm_num at hy ⊢
      linarith [B_three hy]
    have hn' : 3 ≤ n := by omega
    have h3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn'
    have haux : ∀ t : ℝ, 1 ≤ t → t ≤ (n+1:ℝ)/2 → (n+1:ℝ)*B (n+1) t ≤ 3/2 := by
      intro t ht ht'
      have hB := ih hn' (y := t) ⟨ht,by linarith⟩
      have hP : (n:ℝ) * nodalProduct n t ≤ t-1 := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
        have htk : t-1 ≤ (k:ℝ) := by rw [hk,Nat.cast_succ] at ht'; linarith
        have hp := product_interior (n := k) (by omega) (y := t-1) ⟨by linarith,htk⟩
        rw [hk,Nat.cast_succ,product_left,abs_of_nonneg (by linarith : 0 ≤ t)]
        simpa only [show (1:ℝ)+(t-1) = t by ring] using hp
      rw [B_step,abs_of_nonpos (by linarith : t-((n:ℝ)+1) ≤ 0)]
      apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < n)
      nlinarith only [hP,ht,mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ (n:ℝ)+1-t)]
    rw [Nat.cast_succ] at hy ⊢
    obtain ⟨hl,hu⟩ := hy
    by_cases h : y ≤ ((n:ℝ)+1)/2
    · exact haux y hl h
    · rw [← B_reflect,Nat.cast_succ]
      exact haux _ (by linarith) (by linarith)

theorem weighted_interior (hn : 3 ≤ n) (hy : y ∈ Icc (1:ℝ) (n-1))
    {b : ℕ → ℝ} {β : ℝ} (hb : ∀ i ∈ range (n+1), b i ≤ β) (hβ : 0 ≤ β) :
    (n:ℝ) * envelope n b y ≤ β * (3/2) := by
  have he : envelope n b y ≤ β * B n y := by
    simp only [envelope,B,one_mul,← mul_div_assoc,mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hb i hi)
      (prod_nonneg fun j _ => abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (B_interior hn hy) hβ)

end Whitney.Sendov
