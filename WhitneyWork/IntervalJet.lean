import WhitneyLean
import WhitneyWork.IntervalPairTest

/-! Exact values of the derivative at rational arguments, including 1. -/
open Set Whitney.Kryakin
namespace Whitney.Maximum.Flow.Node

structure Jet where
  p : ℕ
  b : ℕ
  d : ℕ

def jet (K v : ℕ) : List ℕ → Jet
  | [] => ⟨1,0,1⟩
  | j::rest =>
     let x := jet K v rest
     ⟨x.p*(j*v-K),x.p*v+x.b*(j*v-K),x.d*(j*v)⟩

def factorsList (n : ℕ) := (List.range' 1 n).erase (middle n)

theorem list_eq (n : ℕ) : (factorsList n).toFinset = support n := by
  ext i
  simp only [factorsList,List.mem_toFinset,support,Finset.mem_erase,mem_indices]
  by_cases he : i=middle n
  · subst i
    exact iff_of_false ((List.nodup_range' (s := 1) (n := n)).not_mem_erase)
      (by simp)
  rw [List.mem_erase_of_ne he,List.mem_range']
  simp only [one_mul]
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨he,by omega,by omega⟩
  · intro h
    exact ⟨i-1,by omega,by omega⟩

noncomputable def poly (l : List ℕ) (x : ℝ) :=
  (l.map (fun j : ℕ => (1:ℝ)-x/(j:ℝ))).prod

theorem poly_phi (n : ℕ) : poly (factorsList n) = phi n := by
  funext x
  change _ = ∏ j ∈ support n, (1-x/(j:ℝ))
  rw [← list_eq,factorsList,List.prod_toFinset _ ((List.nodup_range' (s:=1) (n:=n)).erase (middle n))]
  unfold poly
  simp

variable {K v n : ℕ}
theorem jet_spec (hv : 0 < v) (h : K ≤ v) (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) :
    let x := jet K v l
    0 < x.d ∧ poly l (K/v) = (x.p:ℝ)/x.d ∧
    HasDerivAt (poly l) (-((x.b:ℝ)/x.d)) (K/v) := by
  induction l with
  | nil =>
    simp [jet,poly,show poly [] = fun _ => 1 by funext t;simp [poly] ]
    exact hasDerivAt_const _ _
  | cons j l ih =>
    have hj := hl j List.mem_cons_self
    have hjv : K ≤ j*v := h.trans (Nat.le_mul_of_pos_left _ hj)
    obtain ⟨hd,hp,hb⟩ := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    have ht : poly (j::l) = fun t => (1-t/j)*poly l t := by funext t;simp [poly]
    rw [ht]
    simp only [jet,Nat.cast_mul,Nat.cast_add,Nat.cast_sub hjv]
    refine ⟨by positivity,?_,?_⟩
    · rw [hp]
      field_simp
    · have he := (((hasDerivAt_id' ((K:ℝ)/v)).div_const (j:ℝ)).const_sub 1).fun_mul hb
      convert he using 1
      rw [hp]
      field_simp
      ring

def sampleJet (n K v : ℕ) := jet K v (factorsList n)

theorem sample_eq (hv : 0 < v) (h : K ≤ v) (n : ℕ) :
    0 < (sampleJet n K v).d ∧
    psi n (K/v) = ((sampleJet n K v).b:ℝ)/(sampleJet n K v).d := by
  have hh (i : ℕ) (hi : i ∈ factorsList n) : 0 < i := by
    have he := List.mem_toFinset.mpr hi
    rw [list_eq] at he
    exact (mem_indices.mp (Finset.mem_erase.mp he).2).1
  obtain ⟨hd,_,hx⟩ := jet_spec hv h (factorsList n) hh
  rw [poly_phi] at hx
  exact ⟨hd,by rw [psi,hx.deriv,neg_neg];rfl⟩

theorem psi_anti (hn : 9 ≤ n) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    psi n b ≤ psi n a := by
  rcases hab.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (psi n)
    (fun z => -(psi n z)*hazard (support n) z) h (psi_cont n).continuousOn
    (fun _ hx => psi_derivative hn (hx.2.trans_le hb))
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  exact sub_nonpos.mp (he ▸ mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (psi_nonneg n (hr.2.le.trans hb)))
      (hazard_nonneg hn (hr.2.trans_le hb))) (sub_nonneg.mpr h.le))

end Whitney.Maximum.Flow.Node
