import WhitneyLean

/-!
The first interval in Tsvetkov's Lemma 4. We need just the last inequality
of (3.1). For j = 1,...,N let d j = 1/j and b j = βⱼ/j. The result holds
also for nonuniform reciprocal nodes d j, with the first one equal to one.
No differentiability is used for the converse.
-/

open Finset Set
noncomputable section
namespace Whitney.Sendov

variable {s : Finset ℕ} {d b : ℕ → ℝ} {y : ℝ}

def cardZero (s : Finset ℕ) (d : ℕ → ℝ) (y : ℝ) := ∏ i ∈ s, (1 - y * d i)

def majorant (s : Finset ℕ) (d b : ℕ → ℝ) (y : ℝ) :=
  cardZero s d y + y * ∑ i ∈ s, b i * cardZero (s.erase i) d y

theorem product_bounds (hd : ∀ i ∈ s, d i ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ cardZero s d y ∧
    1 - y * ∑ i ∈ s, d i ≤ cardZero s d y ∧
    cardZero s d y * (1 + y * ∑ i ∈ s, d i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp [cardZero]
  | @insert i t hi ih =>
    have hdt : ∀ j ∈ t, d j ∈ Icc (0:ℝ) 1 := fun j hj => hd j (mem_insert_of_mem hj)
    obtain ⟨hp,hl,hr⟩ := ih hdt
    have hu := hd i (mem_insert_self i t)
    have h0 := mul_nonneg hy.1 hu.1
    have h1 : 0 ≤ 1 - y*d i :=
      sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hu.2 hy.1).trans (by simpa using hy.2))
    have ht := mul_nonneg hy.1 (sum_nonneg (s := t) (f := d) fun j hj => (hdt j hj).1)
    rw [show cardZero (insert i t) d y = (1-y*d i)*cardZero t d y by
      simp only [cardZero,prod_insert hi], sum_insert hi]
    refine ⟨mul_nonneg h1 hp, ?_, ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left hl h1, mul_nonneg h0 ht]
    · have h : (1-y*d i)*(1+y*(d i + ∑ j ∈ t, d j)) ≤ 1+y*∑ j ∈ t, d j := by
        nlinarith only [mul_nonneg h0 (add_nonneg h0 ht)]
      nlinarith only [mul_le_mul_of_nonneg_left h hp,hr]

theorem erase_le_first (hfirst : 1 ∈ s) (h1 : d 1 = 1)
    (hd : ∀ i ∈ s, d i ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) {i : ℕ} (hi : i ∈ s) :
    cardZero (s.erase i) d y ≤ cardZero (s.erase 1) d y := by
  by_cases he : i = 1
  · rw [he]
  have h := (product_bounds (s := (s.erase i).erase 1) (d := d)
    (fun j hj => hd j (mem_of_mem_erase (mem_of_mem_erase hj))) hy).1
  unfold cardZero at *
  rw [← prod_erase_mul _ _ (mem_erase.mpr ⟨Ne.symm he,hfirst⟩ : 1 ∈ s.erase i),
      ← prod_erase_mul _ _ (mem_erase.mpr ⟨he,hi⟩ : i ∈ s.erase 1), erase_right_comm,h1]
  rw [erase_right_comm] at h
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (hd i hi).2 hy.1) _) h

theorem first_estimate (hfirst : 1 ∈ s) (h1 : d 1 = 1)
    (hd : ∀ i ∈ s, d i ∈ Icc (0:ℝ) 1) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hy : y ∈ Icc (0:ℝ) 1) :
    majorant s d b y ≤ cardZero (s.erase 1) d y * (1-y+y*∑ i ∈ s, b i) := by
  have h : ∑ i ∈ s, b i * cardZero (s.erase i) d y ≤
      (∑ i ∈ s, b i) * cardZero (s.erase 1) d y := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (erase_le_first hfirst h1 hd hy hi) (hb i hi)
  have he : cardZero s d y = cardZero (s.erase 1) d y * (1-y) := by
    unfold cardZero
    rw [← prod_erase_mul _ _ hfirst,h1,mul_one]
  unfold majorant
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left h hy.1]

theorem one_sum_iff (hfirst : 1 ∈ s) (h1 : d 1 = 1)
    (hd : ∀ i ∈ s, d i ∈ Icc (0:ℝ) 1) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∀ y ∈ Icc (0:ℝ) 1, majorant s d b y ≤ 1) ↔ ∑ i ∈ s, b i ≤ ∑ i ∈ s, d i := by
  constructor
  · intro hm
    let H := ∑ i ∈ s, d i
    let T := ∑ i ∈ s, b i
    have hH : 0 ≤ H := sum_nonneg fun i hi => (hd i hi).1
    by_contra! h
    change H < T at h
    let v := T*H+T
    have hT : 0 < T := lt_of_le_of_lt hH h
    have hv : 0 < v := add_pos_of_nonneg_of_pos (mul_nonneg hT.le hH) hT
    let t := (T-H)/v
    have ht : 0 < t := div_pos (sub_pos.mpr h) hv
    have ht1 : t ∈ Icc (0:ℝ) 1 :=
      ⟨ht.le,(div_le_one hv).mpr (by unfold v; linarith [mul_nonneg hT.le hH])⟩
    have hp : 1-t*H ≤ cardZero s d t := (product_bounds hd ht1).2.1
    have hsum : T*(1-t*H) ≤ ∑ i ∈ s, b i * cardZero (s.erase i) d t := by
      unfold T
      rw [sum_mul]
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hb i hi)
      have hd' : ∀ j ∈ s.erase i, d j ∈ Icc (0:ℝ) 1 := fun j hj => hd j (mem_of_mem_erase hj)
      refine hp.trans ?_
      unfold cardZero
      rw [← prod_erase_mul _ _ hi]
      exact mul_le_of_le_one_right (product_bounds hd' ht1).1
        (sub_le_self _ (mul_nonneg ht.le (hd i hi).1))
    have hz : t*(T*H+T) = T-H := div_mul_cancel₀ _ hv.ne'
    have hz' : 0 < T-H-t*T*H := by nlinarith only [hz,mul_pos ht hT]
    have hm' := hm t ht1
    unfold majorant at hm'
    nlinarith only [hm',hp,mul_le_mul_of_nonneg_left hsum ht.le,mul_pos ht hz']
  · intro hs t ht
    obtain ⟨hr,_,hprod⟩ := product_bounds
      (s := s.erase 1) (d := d) (fun i hi => hd i (mem_of_mem_erase hi)) ht
    refine (first_estimate hfirst h1 hd hb ht).trans (le_trans ?_ hprod)
    apply mul_le_mul_of_nonneg_left _ hr
    rw [← add_sum_erase _ d hfirst,h1] at hs
    nlinarith only [mul_le_mul_of_nonneg_left hs ht.1]

end Whitney.Sendov
