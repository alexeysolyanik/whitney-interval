import WhitneyLean
import WhitneyWork.IntervalIncrease

/-! Reduction of the near part to the right end of the range of x. -/
open Set Polynomial Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum.Flow

open Shift
variable {n : ℕ} {u p q x t c : ℝ}

theorem first_budget (hn : 9 ≤ n) : budget n 0 = 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold budget h Kryakin.alpha
  simp only [Nat.cast_zero, zero_div,sub_zero,one_mul,Nat.zero_min,Nat.sub_zero]
  obtain ⟨k,hk⟩ : ∃ k : ℕ, n/2=k+1 := ⟨n/2-1,by omega⟩
  rw [hk,leftWeight]
  simp [hn'.ne']

theorem rise (hn : 9 ≤ n) (hp : p ∈ Icc (0:ℝ) (1/4))
    (hs : p*harmonicSum n ≤ 1/4) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-phi n t)*(1-2/(n:ℝ)) ≤ deriv (slopePoly n) (t+h n t*p)-deriv (slopePoly n) p := by
  let z := t+h n t*p
  have hq : z = p+h n p*t := by unfold z h;ring
  have hv := safe hn (show p ∈ Icc (0:ℝ) (1/2) from ⟨hp.1,by linarith [hp.2]⟩)
  have he : p ≤ z := by
    rw [hq]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith [hv.1]) ht.1)
  have hf : z ≤ 1+p := by
    rw [hq];linarith [mul_le_of_le_one_left ht.1 hv.2,ht.2]
  have h₁ := full_increase hn (show p ∈ Icc (0:ℝ) 1 from ⟨hp.1,by linarith [hp.2]⟩) hs ht hq
  have h₂ : 0 ≤ 1-phi n t :=
    sub_nonneg.mpr (grid_unit (Finset.erase_subset (middle n) (indices n)) ht).2
  have h₃ : (∑ i ∈ indices n, budget n i / (i:ℝ) * tangentAt n i z) ≤
      ∑ i ∈ indices n, budget n i / (i:ℝ) * tangentAt n i p := by
    refine Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (slope_drop hp.2 hp.1 hs he hf i) ?_
    have hi' := (mem_indices.mp hi).2
    have hu : 0 ≤ h n (i:ℝ) := sub_nonneg.mpr
      ((div_le_one (by exact_mod_cast (show 0<n by omega) : 0 < (n:ℝ))).mpr
         (by exact_mod_cast hi'))
    exact div_nonneg (mul_nonneg hu (alpha_bounds n i).1) (Nat.cast_nonneg _)
  rw [slopePoly_eval,slopePoly_eval,expanded,expanded,first_budget hn,mul_one,mul_one]
  exact (mul_le_of_le_one_right h₂ (sub_le_self _ (by positivity))).trans
    (by change _ ≤ deriv (fullProduct n) z - _ - _
        linarith only [h₁,h₃])

def shiftNumerator (n : ℕ) (t x : ℝ) :=
  inc n t (slopePoly n) x - (1-phi n t)*(1-2/(n:ℝ))*x

theorem shift_rise (hn : 9 ≤ n) (hu : u ≤ 1/4) (hs : u*harmonicSum n ≤ 1/4)
    (ht : t ∈ Icc (0:ℝ) 1) : MonotoneOn (shiftNumerator n t) (Icc 0 u) := by
  have hn' : (9:ℝ) ≤ n := by exact_mod_cast hn
  have ht' : 0 < h n t :=
    sub_pos.mpr ((div_lt_one (by linarith : 0 < (n:ℝ))).mpr (by linarith [ht.2]))
  let D := fun p : ℝ => deriv (slopePoly n) (t+h n t*p)-deriv (slopePoly n) p -
      (1-phi n t)*(1-2/(n:ℝ))
  have hd (p : ℝ) : HasDerivAt (shiftNumerator n t) (D p) p := by
    have hh := (inc_diff (slopePoly_diff n) ht'.ne' p).fun_sub
      ((hasDerivAt_id' p).const_mul ((1-phi n t)*(1-2/(n:ℝ))))
    simp only [mul_one] at hh
    exact hh
  have hc : Continuous (shiftNumerator n t) :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨z,hz,h₁⟩ := exists_hasDerivAt_eq_slope (shiftNumerator n t) D h hc.continuousOn
    (fun z _ => hd z)
  have hm := harmonic_nine hn
  have hz' := hz.2.le.trans hb.2
  have h₂ : 0 ≤ D z :=
    sub_nonneg.mpr (rise hn ⟨ha.1.trans hz.1.le,hz'.trans hu⟩
      ((mul_le_mul_of_nonneg_right hz' (by linarith : 0 ≤ harmonicSum n)).trans hs) ht)
  rw [eq_div_iff (sub_pos.mpr h).ne'] at h₁
  exact sub_nonneg.mp (h₁ ▸ mul_nonneg h₂ (sub_nonneg.mpr hab) :
    0 ≤ shiftNumerator n t b - shiftNumerator n t a)

theorem moving_of_site (hn : 9 ≤ n) (hl : 0 ≤ u) (hu : u ≤ 1/4)
    (he : u*harmonicSum n ≤ 1/4) (ht : t ∈ Icc (0:ℝ) 1) (site : Site n t c)
    (hc : 1 + shiftNumerator n t u / h n u + c ≤ cap) : moving n u t := by
  refine ⟨slopePoly n,c,slopePoly_diff n,slope_lemma hn hu he ht,site,?_⟩
  intro x hx
  have hm := shift_rise hn hu he ht
  have h₁ := hm hx (show u ∈ Icc (0:ℝ) u from ⟨hl,le_rfl⟩) hx.2
  have h₂ := hm (show (0:ℝ) ∈ Icc (0:ℝ) u from ⟨le_rfl,hl⟩) hx hx.1
  have h₃ : shiftNumerator n t 0 = 0 := by simp [shiftNumerator,inc]
  rw [h₃] at h₂
  have h₄ : h n u ≤ h n x :=
    sub_le_sub_left (div_le_div_of_nonneg_right hx.2 (Nat.cast_nonneg _)) _
  have h₅ : 0 < h n u := by
    linarith [(safe hn (show u ∈ Icc (0:ℝ) (1/2) from ⟨hl,by linarith⟩)).1]
  have h₆ := (div_le_div_of_nonneg_right h₁ (h₅.le.trans h₄)).trans
    (div_le_div_of_nonneg_left (h₂.trans h₁) h₅ h₄)
  rw [show inc n t (slopePoly n) x / h n x -
      (1-phi n t)*((1-2/(n:ℝ))*x/h n x) = shiftNumerator n t x / h n x by
        unfold shiftNumerator;ring]
  linarith only [hc,h₆]

end Whitney.Maximum.Flow
