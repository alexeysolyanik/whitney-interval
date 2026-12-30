import WhitneyLean
import WhitneyWork.IntervalRows
import WhitneyWork.IntervalJet

/-! Exact rational evaluation of the Bernstein coefficients for Section 11. -/
open Set Whitney.Kryakin
namespace Whitney.Maximum.Flow.Q
open Shift
variable {n d : ℕ} {a b u c : ℚ} {l : List ℕ}

theorem order_swap (d : ℕ) (p : ℕ → ℝ) (a b r s : ℝ) :
    bernLinear (d+1) (bernLinear d p a b) r s =
    bernLinear (d+1) (bernLinear d p r s) a b := by
  funext i
  simp only [bernLinear]
  split_ifs <;> first | omega | ring

theorem order_invariant (a h : ℝ) {k : List ℕ} (e : l.Perm k) :
    productCoeffs a h l = productCoeffs a h k := by
  induction e with
  | nil => rfl
  | cons _ e ih => rw [productCoeffs,productCoeffs,ih,e.length_eq]
  | swap => simp only [productCoeffs,List.length_cons];apply order_swap
  | trans _ _ f g => exact f.trans g

def idx (n : ℕ) := (List.range (n+1)).erase 0
theorem idx_clean (n : ℕ) : (idx n).Nodup := (List.nodup_range).erase 0
theorem idx_set (n : ℕ) : (idx n).toFinset = indices n := by
  ext j
  simp only [idx,List.mem_toFinset,indices,Finset.mem_erase,Finset.mem_range]
  by_cases he : j=0
  · subst j
    exact iff_of_false (List.nodup_range.not_mem_erase) (by simp)
  simp [List.mem_erase_of_ne he,he]

theorem sub_set (n j : ℕ) : ((idx n).erase j).toFinset = (indices n).erase j := by
  rw [← idx_set]
  ext i
  simp only [List.mem_toFinset,Finset.mem_erase]
  by_cases he : i=j
  · subst i
    exact iff_of_false (idx_clean n).not_mem_erase (by simp)
  rw [List.mem_erase_of_ne he]
  exact (and_iff_right he).symm

theorem prod_cast (a b : ℚ) (hl : l.Nodup) {S : Finset ℕ} (he : l.toFinset = S) :
    (fun i => (qProduct a (b-a) l i:ℝ)) = productCoeffs a (b-a) S.toList := by
  have ep : l.Perm S.toList := by
    refine (List.perm_ext_iff_of_nodup hl (Finset.nodup_toList _)).mpr ?_
    intro j
    rw [Finset.mem_toList,← he,List.mem_toFinset]
  rw [← order_invariant _ _ ep]
  funext i
  rw [qProduct_cast,Rat.cast_sub]

def total (l : List ℕ) (p : ℕ → ℚ) := (l.map p).sum

theorem total_cast (p : ℕ → ℚ) (hl : l.Nodup) {S : Finset ℕ} (he : l.toFinset = S) :
    (total l p : ℝ) = ∑ j ∈ S, (p j:ℝ) := by
  rw [← he,List.sum_toFinset _ hl,total]
  simp
  rfl

def prod (l : List ℕ) (a : ℚ) := (l.map (fun j : ℕ => 1-a/(j:ℚ))).prod

theorem coeff_cast (n : ℕ) (a : ℚ) : (prod (mainIndices n) a:ℝ) = phi n a := by
  change _ = ∏ j ∈ (indices n).erase (middle n), (1-(a:ℝ)/(j:ℝ))
  rw [← mainIndices_set,List.prod_toFinset _ (mainIndices_nodup n),prod]
  simp [Function.comp_def]

def alpha (n j : ℕ) := qLeftWeight n (min j (n-j)) (n/2-min j (n-j))

theorem alpha_cast (n j : ℕ) : (alpha n j:ℝ) = Kryakin.alpha n j :=
  qLeftWeight_cast _ _ _

def lineH (n : ℕ) (a : ℚ) := 1-a/n
theorem h_cast (n : ℕ) (a : ℚ) : (lineH n a:ℝ) = h n a := by
  simp [lineH,h]

def coefficient (n : ℕ) (i : ℕ) : ℚ := qChoose n i
theorem uni_cast (n i : ℕ) : (coefficient n i:ℝ) = unity n i := by
  simp [coefficient,qChoose_eq,unity]

end Whitney.Maximum.Flow.Q
