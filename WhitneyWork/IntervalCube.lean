import WhitneyLean
import WhitneyWork.IntervalCredits

/-! Convex interpolation on the box for two contacts and a free point. -/
namespace Whitney.Successive.Sums.Rounded
open Atlas Set
noncomputable section
variable {ws cs : List ℕ} {p q p' q' t : ℝ}

def PlacedAt (ws cs : List ℕ) (p q y : ℝ) :=
  ∃ X, Frame ws X p q ∧ X 4 = y ∧ ∀ w ∈ cs, active w X

theorem rangeMix {b j : ℕ} {x y : ℝ}
    (a : rangeAt b j x) (c : rangeAt b j y) (ht : t ∈ Icc (0:ℝ) 1) :
    rangeAt b j ((1-t)*x+t*y) := by
  have e := sub_nonneg.mpr ht.2
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left a.1 e, mul_le_mul_of_nonneg_left c.1 ht.1],
    by linarith only [mul_le_mul_of_nonneg_left a.2 e,mul_le_mul_of_nonneg_left c.2 ht.1]⟩

theorem withinMix {b : ℕ} {x y : ℝ}
    (a : Within b p q x) (c : Within b p' q' y) (ht : t ∈ Icc (0:ℝ) 1) :
    Within b ((1-t)*p+t*p') ((1-t)*q+t*q') ((1-t)*x+t*y) :=
  ⟨rangeMix a.1 c.1 ht,rangeMix a.2.1 c.2.1 ht,rangeMix a.2.2 c.2.2 ht⟩

theorem jointMix {x y : ℝ} (a : PlacedAt ws cs p q x) (b : PlacedAt ws cs p' q' y) (ht : t ∈ Icc (0:ℝ) 1) :
    PlacedAt ws cs ((1-t)*p+t*p') ((1-t)*q+t*q') ((1-t)*x+t*y) := by
  obtain ⟨X,u,e,h⟩ := a
  obtain ⟨Y,v,d,k⟩ := b
  refine ⟨fun i => (1-t)*X i+t*Y i,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simp [u.start,v.start]
  · simp only [u.first,v.first]
  · simp only [u.second,v.second]
  · simp [u.last,v.last]
  · intro i
    have hu := sub_nonneg.mpr ht.2
    exact ⟨add_nonneg (mul_nonneg hu (u.mem i).1) (mul_nonneg ht.1 (v.mem i).1),
      by linarith only [mul_le_mul_of_nonneg_left (u.mem i).2 hu,
        mul_le_mul_of_nonneg_left (v.mem i).2 ht.1]⟩
  · intro w hw he
    obtain ⟨a₁,a₂⟩ := u.steps w hw he
    obtain ⟨b₁,b₂⟩ := v.steps w hw he
    unfold chain
    constructor
    · linarith only [congrArg (fun z : ℝ => (1-t)*z) a₁,congrArg (fun z : ℝ => t*z) b₁]
    · linarith only [congrArg (fun z : ℝ => (1-t)*z) a₂,congrArg (fun z : ℝ => t*z) b₂]
  · simp only [e,d]
  · intro w hw
    have hu := h w hw
    have hv := k w hw
    unfold active at hu hv ⊢
    split at hu <;> rename_i hh
    · simp [hh] at hv ⊢
      convert withinMix hu hv ht using 1 <;> ring
    · simp [hh] at hv ⊢
      exact withinMix hu hv ht

theorem atPair {y x : ℝ} (a : PlacedAt ws cs p q y) (b : PlacedAt ws cs p' q y)
    (hx : p ≤ x) (hy : x ≤ p') : PlacedAt ws cs x q y := by
  obtain ⟨u,ht,he⟩ := between hx hy
  have h := jointMix a b ht
  rwa [he,show (1-u)*q+u*q=q by ring,show (1-u)*y+u*y=y by ring] at h

theorem atFour {a b c d y : ℝ} (h₁ : PlacedAt ws cs a c y) (h₂ : PlacedAt ws cs b c y)
    (h₃ : PlacedAt ws cs a d y) (h₄ : PlacedAt ws cs b d y)
    (ha : p ∈ Icc a b) (hc : q ∈ Icc c d) : PlacedAt ws cs p q y := by
  obtain ⟨u,ht,he⟩ := between hc.1 hc.2
  have h := jointMix (atPair h₁ h₂ ha.1 ha.2) (atPair h₃ h₄ ha.1 ha.2) ht
  rwa [he,show (1-u)*p+u*p=p by ring,show (1-u)*y+u*y=y by ring] at h

theorem atEnds {a b y : ℝ} (l : PlacedAt ws cs p q a) (h : PlacedAt ws cs p q b)
    (hy : y ∈ Icc a b) : PlacedAt ws cs p q y := by
  obtain ⟨u,ht,he⟩ := between hy.1 hy.2
  have e := jointMix l h ht
  rwa [he,show (1-u)*p+u*p=p by ring,show (1-u)*q+u*q=q by ring] at e

theorem point_frame {V : Grid} {a b : ℕ} (h : checkVertex ws V a b = true) :
    Frame ws (point V) (val a) (val b) := by
  simp only [checkVertex,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hv,hz⟩,h₁⟩,h₂⟩,hh⟩ := h
  have hd : 0 < (V 3:ℝ) := Nat.cast_pos.mpr hv
  have coinc {i e : ℕ} (hc : coincides V i e = true) : point V i = val e := by
    have hn : entry V i * den e = num e * V 3 := Nat.beq_eq.mp hc
    apply (div_eq_div_iff hd.ne' (by unfold den; positivity : (den e:ℝ) ≠ 0)).mpr
    exact_mod_cast hn
  refine ⟨?_,coinc h₁,coinc h₂,?_,?_,?_⟩
  · simp [point,entry,hz]
  · simp [point,entry,hd.ne']
  · intro i
    exact ⟨div_nonneg (by positivity) hd.le,(div_le_one hd).mpr
      (by exact_mod_cast min_le_right (V i) (V 3))⟩
  · intro w hw ht
    specialize hh w hw
    simp only [ht,Nat.beq_refl,Bool.not_true,Bool.false_or,aligned,Bool.and_eq_true,
      Nat.beq_eq] at hh
    unfold chain point
    constructor
    · rw [← add_div,← mul_div_assoc]
      exact congrArg (fun t : ℝ => t/V 3) (by exact_mod_cast hh.1)
    · rw [← add_div,← mul_div_assoc]
      exact congrArg (fun t : ℝ => t/V 3) (by exact_mod_cast hh.2)

def bracket (b j m x : ℕ) :=
  Nat.ble (num (coord b j)*m) (x*den (coord b j)) &&
  Nat.ble (x*den (coord b (j+1))) (num (coord b (j+1))*m)

theorem bracket_ok {b j m x : ℕ} (hm : 0 < (m:ℝ)) (h : bracket b j m x = true) :
    rangeAt b j ((x:ℝ)/m) := by
  simp only [bracket,Bool.and_eq_true,Nat.ble_eq] at h
  constructor
  · apply (div_le_div_iff₀ (by unfold den; positivity) hm).mpr
    exact_mod_cast h.1
  · apply (div_le_div_iff₀ hm (by unfold den; positivity)).mpr
    exact_mod_cast h.2

def accepts (V : Grid) (w : ℕ) :=
  let b := key w
  let m := V 3
  if reverse w then
    bracket b 0 m (m-entry V 2) && bracket b 2 m (m-entry V 1) &&
      bracket b 4 m (m-entry V (index w))
  else
    bracket b 0 m (entry V 1) && bracket b 2 m (entry V 2) &&
      bracket b 4 m (entry V (index w))

theorem accepts_ok {V : Grid} {w : ℕ} (hv : 0 < (V 3:ℝ)) (h : accepts V w = true) :
    active w (point V) := by
  have eq (i : ℕ) : 1 - point V i = ((V 3-entry V i:ℕ):ℝ)/V 3 := by
    rw [Nat.cast_sub (show entry V i ≤ V 3 from min_le_right _ _)]
    unfold point
    field_simp
  unfold active
  simp only [accepts] at h
  split <;> rename_i e
  · simp [e] at h
    rw [eq,eq,eq]
    exact ⟨bracket_ok hv h.1.1, bracket_ok hv h.1.2, bracket_ok hv h.2⟩
  · simp [e] at h
    exact ⟨bracket_ok hv h.1.1, bracket_ok hv h.1.2, bracket_ok hv h.2⟩

def ready (ws cs : List ℕ) (V : Grid) (a b y : ℕ) :=
  checkVertex ws V a b && coincides V 4 y && cs.all (accepts V)

theorem ready_ok {V : Grid} {a b y : ℕ} (h : ready ws cs V a b y = true) :
    PlacedAt ws cs (val a) (val b) (val y) := by
  simp only [ready,Bool.and_eq_true,List.all_eq_true] at h
  have ha := point_frame h.1.1
  have hv := h.1.1
  simp only [checkVertex,Bool.and_eq_true,Nat.ble_eq] at hv
  have hd : 0 < (V 3:ℝ) := Nat.cast_pos.mpr hv.1.1.1.1
  refine ⟨point V,ha,?_,fun w hw => accepts_ok hd (h.2 w hw)⟩
  have he : entry V 4 * den y = num y * V 3 := Nat.beq_eq.mp h.1.2
  apply (div_eq_div_iff hd.ne' (by unfold den; positivity : (den y:ℝ) ≠ 0)).mpr
  exact_mod_cast he

end
end Whitney.Successive.Sums.Rounded
