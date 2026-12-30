import WhitneyLean
import WhitneyWork.SendovPointwise
import WhitneyWork.SendovThree

/-! No extra condition on the largest weight is needed for the
constant two. The displaced-grid estimate bounds it for n ≥ 5.
For n = 4 it is enough to use the sum at each end. -/
open scoped ENNReal
open Set Polynomial Whitney.Kryakin
noncomputable section
namespace Whitney.Sendov

variable {N i : ℕ} {f : ℝ → ℝ}

theorem denom_prod (hi : i ≤ N) :
    ∏ j ∈ (Finset.range (N+1)).erase i, |(i:ℝ)-j| =
      (i.factorial:ℝ)*(N-i).factorial := by
  induction hi with
  | refl =>
    rw [Finset.range_add_one,Finset.erase_insert (by simp),Nat.sub_self,
      Nat.factorial_zero,Nat.cast_one,mul_one,Nat.factorial_eq_prod_range_add_one,
      Nat.cast_prod,← Finset.prod_range_reflect (fun j => (((j+1:ℕ):ℝ))) i]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [show i-1-j+1=i-j by omega,Nat.cast_sub (by omega : j ≤ i),
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj'.le))]
  | @step n hn ih =>
    change i ≤ n at hn
    rw [Finset.range_add_one (n := n+1), Finset.erase_insert_of_ne (by omega : n+1 ≠ i),
      Finset.prod_insert (by simp),ih,
      show n+1-i=n-i+1 by omega,Nat.factorial_succ]
    have hh : (i:ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_nonpos (by push_cast;linarith : (i:ℝ)- ↑(n+1:ℕ) ≤ 0)]
    rw [Nat.cast_mul,Nat.cast_succ,Nat.cast_succ,Nat.cast_sub hn]
    ring

theorem nodalWeight_eq (hi : i ≤ N) (g : ℝ → ℝ) :
    nodalWeight N g i = (N.choose i : ℝ) * |g (node N i)| := by
  simp only [nodalWeight,abs_inv,Finset.prod_inv_distrib,denom_prod hi]
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial hi)
  simp only [Nat.cast_mul] at h
  rw [← h]
  have h1 : (i.factorial:ℝ) ≠ 0 := by positivity
  have h2 : ((N-i).factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem term_eq_weight (hi : i ∈ positiveNodes N) (g : ℝ → ℝ) :
    |nodeTerm N g i| = nodalWeight N g i / i := by
  have hi0 := (Finset.mem_erase.mp hi).1
  have h0 : 0 ∈ (Finset.range (N+1)).erase i :=
    Finset.mem_erase.mpr ⟨hi0.symm,Finset.mem_range.mpr (by omega)⟩
  have hf : ∏ j ∈ positiveNodes N, (j:ℝ) = N.factorial := by
    have hr : ∏ j ∈ Finset.range (N+1), (if j=0 then (1:ℝ) else j) = N.factorial := by
      rw [Finset.prod_range_succ',Nat.factorial_eq_prod_range_add_one]
      simp only [Nat.succ_ne_zero, ↓reduceIte,Nat.cast_prod,mul_one]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr (by omega : 0 < N+1))] at hr
    simp only [ite_true,one_mul] at hr
    refine Eq.trans ?_ hr
    exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.mem_erase.mp hj).1).symm
  rw [← Finset.mul_prod_erase _ _ hi] at hf
  unfold nodeTerm nodalWeight
  rw [← Finset.mul_prod_erase _ _ h0,Finset.erase_right_comm (a := i) (b := 0)]
  simp only [abs_mul,Finset.abs_prod,abs_inv,Nat.cast_zero,sub_zero,
    Nat.abs_cast,← hf,reciprocal,abs_one,div_eq_mul_inv,Finset.prod_mul_distrib]
  simp_rw [abs_sub_comm (a := (i:ℝ))]
  unfold positiveNodes
  field_simp

def pull (N : ℕ) (g : ℝ → ℝ) := fun t => g (((N:ℝ)+1)*t)

theorem weight_reflect (hN : 0 < N) (hi : i ≤ N) (g : ℝ → ℝ) :
    nodalWeight N (pull N (fun t => g (↑(N+1:ℕ) - t))) (N-i) =
    nodalWeight N (pull N g) i := by
  rw [nodalWeight_eq (by omega),nodalWeight_eq hi,Nat.choose_symm hi]
  have he : node N (N-i) = 1-node N i := by
    unfold node
    rw [Nat.cast_sub hi,sub_div,div_self (by positivity : (N:ℝ) ≠ 0)]
  unfold pull
  simp only [he,Nat.cast_succ, show (N:ℝ)+1-(N+1)*(1-node N i) = (N+1)*node N i by ring]

theorem choose_cell_price {n : ℕ} (H : Normalized n f) (hn : 4 ≤ n) {i : ℕ}
    (hi : 0 < i) (hi' : i < n) {w : ℝ} (hw : 0 ≤ w)
    (hb : ((n:ℝ)+1)*w ≤ n-(i:ℝ)) : (n.choose i:ℝ) * |f (i+w)| ≤ 1 + harmonicSum (n-1) := by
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
  linarith only [hh,hsum]

theorem left_weight (hN : 3 ≤ N) (H : Normalized (N+1) f)
    (hi : 0 < i) (hi' : 2*i ≤ N) :
    nodalWeight N (pull N f) i * ((N:ℝ)+1) ≤ N * (1+harmonicSum N) := by
  have hn : (0:ℝ) < N := by positivity
  have hi2 : 2*(i:ℝ) ≤ N := by exact_mod_cast hi'
  have hi1 : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have he : ((N:ℝ)+1)*(i/N) = i+(i:ℝ)/N := by field_simp
  have hb : (↑(N+1:ℕ)+(1:ℝ))*((i:ℝ)/N) ≤ ↑(N+1:ℕ)-(i:ℝ) := by
    rw [← mul_div_assoc,div_le_iff₀ hn,Nat.cast_succ]
    nlinarith
  have hc := choose_cell_price H (by omega) hi (by omega) (by positivity) hb
  rw [Nat.add_sub_cancel] at hc
  rw [nodalWeight_eq (by omega)]
  simp only [pull,node,he]
  have hch := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq N i)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : i ≤ N+1),Nat.cast_succ] at hch
  rw [mul_right_comm, hch, mul_right_comm, mul_comm _ (↑N+1-(i:ℝ))]
  exact mul_le_mul (by linarith) hc (by positivity) hn.le

theorem weight_cap (hN : 3 ≤ N) (H : Normalized (N+1) f) (hi : i ≤ N) :
    nodalWeight N (pull N f) i * ((N:ℝ)+1) ≤ N * (1+harmonicSum N) := by
  have hl (g : ℝ → ℝ) (hg : Normalized (N+1) g) (j : ℕ) (hj : 2*j ≤ N) :
      nodalWeight N (pull N g) j * ((N:ℝ)+1) ≤ N * (1+harmonicSum N) := by
    by_cases hz : j = 0
    · subst j
      have hh := (hg.node_bound (by omega) (Nat.zero_le _)).le
      simp only [nodalWeight_eq (Nat.zero_le N),pull,node_zero,mul_zero,Nat.choose_zero_right,
        Nat.cast_zero,Nat.cast_one,one_mul] at hh ⊢
      have h1 : 1 ≤ harmonicSum N := by
        have h := harmonic_mono (show 1 ≤ N by omega)
        simpa [harmonicSum] using h
      have h3 : 3 ≤ (N:ℝ) := by exact_mod_cast hN
      nlinarith
    · exact left_weight hN hg (by omega) hj
  rcases le_total (2*i) N with h|h
  · exact hl f H i h
  · rw [← weight_reflect (by omega) hi f]
    exact hl _ H.reflect _ (by omega)

theorem weight_cap_large (hN : 12 ≤ N) (H : Normalized (N+1) f)
    (i : ℕ) (hi : i ∈ Finset.range (N+1)) :
    nodalWeight N (pull N f) i ≤ (N:ℝ)/3 := by
  have h : 1+harmonicSum N ≤ ((N:ℝ)+1)/3 := by
    clear H hi
    induction hN with
    | refl => norm_num [harmonicSum,Finset.sum_range_succ]
    | @step n hn ih =>
      rw [harmonic_succ,Nat.cast_succ]
      have h12 : (12:ℝ) ≤ n := by exact_mod_cast hn
      have hh : 1/((n:ℝ)+1) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (N:ℝ)+1)
  have hc := weight_cap (by omega : 3 ≤ N) H (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  linarith only [hc,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N)]

/-- The nonuniform bound is imposed only on the last sum in (3.1)
of Tsvetkov's paper, with the actual absolute values at the nodes. -/
def NodeSum (N : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, Normalized (N+1) g →
    (∑ i ∈ positiveNodes N, (N.choose i : ℝ) * |pull N g (node N i)| / i) ≤ harmonicSum N

theorem NodeSum.terms (A : NodeSum N) (H : Normalized (N+1) f) :
    ∑ i ∈ positiveNodes N, |nodeTerm N (pull N f) i| ≤
      ∑ i ∈ positiveNodes N, reciprocal i := by
  have he : ∑ i ∈ positiveNodes N, reciprocal i = harmonicSum N := by
    have hz : 0 ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
    rw [positiveNodes,Finset.sum_erase_eq_sub hz,Finset.sum_range_succ']
    simp [reciprocal,harmonicSum]
  rw [he]
  refine Eq.trans_le ?_ (A f H)
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [term_eq_weight hj,nodalWeight_eq (Nat.le_of_lt_succ
    (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)))]

theorem NodeSum.cap (hN : 3 ≤ N) (A : NodeSum N) (H : Normalized (N+1) f)
    (hi : i ≤ N) : nodalWeight N (pull N f) i ≤ 2*N/3 := by
  by_cases hn : N = 3
  · subst N
    have hl (g : ℝ → ℝ) (hg : Normalized (3+1) g) (j : ℕ) (hj : 2*j ≤ 3) :
        nodalWeight 3 (pull 3 g) j ≤ 2*↑(3:ℕ)/3 := by
      have hh := A g hg
      have hj1 : j ≤ 1 := by omega
      interval_cases j
      · have hb := (hg.node_bound (by omega) (Nat.zero_le _)).le
        norm_num [nodalWeight_eq (Nat.zero_le 3),pull] at hb ⊢
        linarith
      · have hm : 1 ∈ positiveNodes 3 := by decide
        have h1 := (Finset.single_le_sum (f := fun i =>
          (Nat.choose 3 i:ℝ) * |pull 3 g (node 3 i)| / i)
          (fun j _ => by positivity) hm).trans hh
        rw [nodalWeight_eq (by decide : 1 ≤ 3)]
        norm_num [harmonicSum,Finset.sum_range_succ] at h1 ⊢
        linarith
    rcases le_total (2*i) 3 with h|h
    · exact hl f H i h
    · rw [← weight_reflect (by decide : 0 < 3) hi f]
      exact hl _ H.reflect _ (by omega)
  have hn4 : 4 ≤ N := by omega
  have hh : 1 + harmonicSum N ≤ 2*((N:ℝ)+1)/3 := by
    clear A H hi hN hn
    induction hn4 with
    | refl => norm_num [harmonicSum,Finset.sum_range_succ]
    | @step n hn ih =>
      rw [harmonic_succ,Nat.cast_succ]
      have h4 : 4 ≤ (n:ℝ) := by exact_mod_cast hn
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3)
        (by linarith : 3 ≤ (n:ℝ)+1)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (N:ℝ)+1)
  linarith only [weight_cap hN H hi,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) N)]

theorem NodeSum.interpolant (hN : 3 ≤ N) (A : NodeSum N) (H : Normalized (N+1) f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |(interp (N+1) (pull N f)).eval x| ≤ 1 := by
  have hn : 0 < N := by omega
  have h3 : 3 ≤ (N:ℝ) := by exact_mod_cast hN
  have hl (g : ℝ → ℝ) (hg : Normalized (N+1) g) (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) :
      |(interp (N+1) (pull N g)).eval t| ≤ 1 := by
    let y := (N:ℝ)*t
    have hu : y / N = t := mul_div_cancel_left₀ _ (by positivity)
    rw [← hu]
    by_cases h : y ≤ 1
    · have h0 := (hg.node_bound (by omega) (Nat.zero_le _)).le
      have hy : y ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (by positivity) ht.1,h⟩
      have h1 : 1 ∈ positiveNodes N := Finset.mem_erase.mpr
        ⟨by decide,Finset.mem_range.mpr (by omega)⟩
      refine (interp_first_abs hn hy (g := pull N g) (by simpa [pull] using h0)).trans ?_
      exact (one_sum_iff h1 (by norm_num [reciprocal]) reciprocal_mem
        (fun i _ => abs_nonneg _)).mpr (A.terms hg) _ hy
    · have hy : y ∈ Icc (1:ℝ) (N-1) := ⟨le_of_not_ge h,by unfold y; nlinarith [ht.2]⟩
      have hw := weighted_interior hN hy (b := nodalWeight N (pull N g)) (β := 2*N/3)
        (fun _ hi => A.cap hN hg (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (by positivity)
      refine (interp_envelope hn (g := pull N g) (b := nodalWeight N (pull N g))
        (fun _ _ => le_rfl) y).trans ?_
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
      linarith
  by_cases h : x ≤ 1/2
  · exact hl f H x ⟨hx.1,h⟩
  have hr := hl _ H.reflect (1-x) ⟨by linarith [hx.2],by linarith⟩
  have he : pull N (fun t => f (↑(N+1:ℕ)-t)) = fun t => pull N f (1-t) := by
    funext t
    simp only [pull,Nat.cast_succ]
    congr 1
    ring
  rwa [he,reflected_interp hn,eval_comp,eval_sub,eval_one,eval_X,sub_sub_cancel] at hr

/-- Tsvetkov's inequality for the difference between the two
interpolating polynomials, subject only to the last nodal sum. -/
theorem NodeSum.mean_error (hN : 3 ≤ N) (A : NodeSum N)
    (hf : ContinuousOn f (Icc 0 1)) (hw : modulus (N+1) f (Icc 0 1) ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |(interp (N+1) f).eval x - (meanPoly (N+1) f).eval x| ≤ 1 := by
  let n := N+1
  have hn : 0 < n := by unfold n;omega
  let g := fun t => 1 * residual n f (t/n)
  have hc : Normalized n g := by
    refine ⟨dilate_residual hn hf _,?_⟩
    unfold g
    rw [dilate_modulus hn,abs_one,ENNReal.ofReal_one,one_mul]
    exact hw
  have he : pull N g = residual (N+1) f := by
    funext t
    have hh : (N:ℝ)+1 = n := by simp [n]
    simp only [pull,g,hh,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0),one_mul]
    rfl
  have hb := A.interpolant hN hc hx
  rw [he] at hb
  unfold Kryakin.residual at hb
  rw [interp_sub (by omega) f (meanPoly_degree (by omega) f),eval_sub] at hb
  exact hb

theorem second_of_node_sum (A : ∀ N, 3 ≤ N → NodeSum N) {n : ℕ} (hn : 2 ≤ n) :
    IsInterpolationBound n 2 := by
  by_cases h : n = 2
  · subst n
    exact fun f hf => (order_two f hf).trans (mul_le_mul_left (by norm_num : (1:ℝ≥0∞) ≤ 2) _)
  by_cases h' : n = 3
  · subst n
    exact fun f hf => (order_three_short f hf).trans
      (mul_le_mul_left (by norm_num : ENNReal.ofReal (12857/10000) ≤ 2) _)
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  apply admissible_of_pointwise (by norm_num)
  rintro x hx _ ⟨g,hg,hω,rfl⟩
  have hh := (theorem_one (n := N+1) (by omega)).1.1 g hg
  rw [one_mul] at hh
  have he := (supDist_le_iff.mp hh x hx).trans hω
  rw [Real.eNorm_eq_ofReal_abs,abs_sub_comm,← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one] at he
  refine (abs_sub_le _ ((meanPoly (N+1) g).eval x) _).trans ?_
  linarith [(A N (by omega)).mean_error (by omega) hg hω hx]

end Whitney.Sendov
