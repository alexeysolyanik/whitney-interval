import WhitneyLean
import WhitneyWork.MaximumRecover

/-! The sum of N layers has third modulus at most (N+28)B. Its values
at the prescribed integers are exactly N times the original values. -/
open scoped ENNReal
open Set Polynomial Filter
noncomputable section
namespace Whitney.Maximum

open Finset
variable {z : ℤ → ℝ} {S : Finset ℤ} {B x y u v : ℝ}

def layers (z : ℤ → ℝ) (S : Finset ℤ) (N : ℕ) (t : ℝ) :=
  ∑ i ∈ range N, spikes z S (width i) t

theorem layers_integer (hz : ∀ k, k ∉ S → z k = 0) (N : ℕ) (k : ℤ) :
    layers z S N k = N * z k := by
  have he (i : ℕ) : spikes z S (width i) k = z k := by
    apply spikes_center hz (width_pos _) (width_small _)
    rw [sub_self,abs_zero]
    exact div_nonneg (width_pos _).le (by norm_num)
  simp [layers,he]

theorem Sample.layers_bound (H : Sample z B) (hz : ∀ k, k ∉ S → z k = 0)
    (N : ℕ) (t : ℝ) : |layers z S N t| ≤ N*B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun i (_ : i ∈ range N) => H.spikes_bound hz (width_pos i) (width_small i) t)).trans ?_)
  simp

theorem Sample.layer_step (H : Sample z B) (hz : ∀ k, k ∉ S → z k = 0)
    (N : ℕ) (hl : 0 ≤ x) (ho : x ≤ v) (e : x+u=2*y) (e' : y+v=2*u) :
    |layers z S N x - 3*layers z S N y + 3*layers z S N u - layers z S N v| ≤
      ((N:ℝ)+28)*B := by
  classical
  let A (t : ℝ) := (range N).filter (fun i => Bad (width i) t)
  have hc (t : ℝ) : (A t).card ≤ 1 :=
    card_le_one.mpr fun _ hi _ hj => bad_once (mem_filter.mp hi).2 (mem_filter.mp hj).2
  let D := A x ∪ A y ∪ A u ∪ A v
  have hD : D.card ≤ 4 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (hc x) (hc y))) (hc u))) (hc v))
  have hs : D ⊆ range N := by
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)) (filter_subset _ _)
  let d (i : ℕ) := spikes z S (width i) x - 3*spikes z S (width i) y +
    3*spikes z S (width i) u - spikes z S (width i) v
  have he : layers z S N x - 3*layers z S N y + 3*layers z S N u - layers z S N v =
      ∑ i ∈ range N, d i := by
    simp only [layers,d,sum_add_distrib,sum_sub_distrib,mul_sum]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ i ∈ range N, (B + if i ∈ D then 7*B else 0)) (sum_le_sum ?_) ?_)
  · intro i hi
    by_cases h : i ∈ D
    · rw [ite_eq_left h]
      have hp (t : ℝ) := abs_le.mp (H.spikes_bound hz (width_pos i) (width_small i) t)
      unfold d
      apply abs_le.mpr
      constructor <;> linarith [hp x,hp y,hp u,hp v]
    · rw [ite_eq_right h,add_zero]
      simp only [D,A,Finset.mem_union,mem_filter,hi,true_and,not_or] at h
      exact H.good_bound hz (width_pos i) (width_small i) h.1.1.1 h.1.1.2 h.1.2 h.2 hl ho e e'
  · rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,Finset.inter_eq_right.mpr hs,
      sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
    have hc' : (D.card:ℝ) ≤ 4 := by exact_mod_cast hD
    nlinarith [H.pos]

theorem diff_three (f : ℝ → ℝ) (x h : ℝ) :
    diff 3 h f x = f x - 3*f (x+h) + 3*f (x+2*h) - f (x+3*h) := by
  norm_num [diff,sum_range_succ,Nat.choose]
  ring

theorem Sample.layers_modulus (H : Sample z B) (hz : ∀ k, k ∉ S → z k = 0)
    (N : ℕ) : modulus 3 (layers z S N) (Ici 0) ≤ ENNReal.ofReal (((N:ℝ)+28)*B) := by
  apply modulus_le_iff.mpr
  intro t h ht
  have hx : 0 ≤ t := by simpa using ht 0 (by decide)
  have hv : 0 ≤ t+3*h := by simpa using ht 3 (by decide)
  rw [Real.eNorm_eq_ofReal_abs,diff_three]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total 0 h with hh|hh
  · exact H.layer_step hz N hx (by linarith) (by ring) (by ring)
  · rw [← abs_neg,show -(layers z S N t - 3*layers z S N (t+h) +
        3*layers z S N (t+2*h) - layers z S N (t+3*h)) =
        layers z S N (t+3*h) - 3*layers z S N (t+2*h) +
        3*layers z S N (t+h) - layers z S N t by ring]
    exact H.layer_step hz N hv (by linarith) (by ring) (by ring)

/-- Continuous test functions give the full drop of any finite sample. -/
theorem Sample.lower (H : Sample z B) {m : ℤ} (hm : 0 ≤ m) :
    ENNReal.ofReal ((z 0-z m)/(2*B)) ≤ WStar 3 := by
  obtain ⟨S,hz⟩ := H.finite
  by_cases ht : WStar 3 = ⊤
  · rw [ht]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal ht,div_le_iff₀ (mul_pos (by norm_num) H.pos)]
  let K := (WStar 3).toReal
  by_contra! h
  have hpos : 0 < z 0-z m - K*(2*B) := sub_pos.mpr h
  obtain ⟨N,hN⟩ := exists_nat_gt ((56*K*B)/(z 0-z m-K*(2*B)))
  rw [div_lt_iff₀ hpos] at hN
  have hp := mul_pos (show (0:ℝ) < N + 28 by positivity) H.pos
  have hc : Continuous (layers z S N) :=
    continuous_finsetSum _ (fun i _ => spikes_cont _ _ _)
  have hl := bounded_test hp hc.continuousOn (fun t _ => H.layers_bound hz N t)
    (H.layers_modulus hz N) (show (0:ℝ) ≤ ((0:ℤ):ℝ) by simp)
    (show (0:ℝ) ≤ m by exact_mod_cast hm)
  rw [layers_integer hz,layers_integer hz,ENNReal.ofReal_le_iff_le_toReal ht,
    div_le_iff₀ (mul_pos (by norm_num) hp)] at hl
  unfold K at hN
  linarith only [hN,hl]

end Whitney.Maximum
