import WhitneyLean
import WhitneyWork.IntervalBalance
import WhitneyWork.IntervalRegions

/-! A sum remains valid under simultaneous convex interpolation of all
its arguments. A single list of labels is used at every vertex. -/
namespace Whitney.Successive.Sums
open Set Atlas
def Realized (ws : List ℕ) (p q : ℝ) := ∃ X, Frame ws X p q
variable {ws : List ℕ} {p q p' q' t : ℝ}

theorem mix (a : Realized ws p q) (b : Realized ws p' q') (ht : t ∈ Icc (0:ℝ) 1) :
    Realized ws ((1-t)*p+t*p') ((1-t)*q+t*q') := by
  obtain ⟨X,x⟩ := a
  obtain ⟨Y,y⟩ := b
  refine ⟨fun i => (1-t)*X i+t*Y i,?_,?_,?_,?_,?_,?_⟩
  · simp [x.start,y.start]
  · simp only [x.first,y.first]
  · simp only [x.second,y.second]
  · simp [x.last,y.last]
  · intro i
    have hu := sub_nonneg.mpr ht.2
    exact ⟨add_nonneg (mul_nonneg hu (x.mem i).1) (mul_nonneg ht.1 (y.mem i).1),
      by linarith only [mul_le_mul_of_nonneg_left (x.mem i).2 hu,
        mul_le_mul_of_nonneg_left (y.mem i).2 ht.1]⟩
  · intro w hw he
    obtain ⟨a₁,a₂⟩ := x.steps w hw he
    obtain ⟨b₁,b₂⟩ := y.steps w hw he
    unfold chain
    constructor
    · linarith only [congrArg (fun z : ℝ => (1-t)*z) a₁,congrArg (fun z : ℝ => t*z) b₁]
    · linarith only [congrArg (fun z : ℝ => (1-t)*z) a₂,congrArg (fun z : ℝ => t*z) b₂]

theorem between {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t ∈ Icc (0:ℝ) 1, (1-t)*a+t*b=x := by
  rcases (ha.trans hb).eq_or_lt with h | h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  have ht := sub_pos.mpr h
  exact ⟨(x-a)/(b-a),⟨div_nonneg (by linarith) ht.le,(div_le_one ht).mpr (by linarith)⟩,
    by field_simp; ring⟩

theorem horizontal {x : ℝ} (a : Realized ws p q) (b : Realized ws p' q)
    (hx : p ≤ x) (hy : x ≤ p') : Realized ws x q := by
  obtain ⟨t,ht,he⟩ := between hx hy
  have h := mix a b ht
  rwa [he,show (1-t)*q+t*q=q by ring] at h

theorem rectangle {a b c d : ℝ}
    (h₁ : Realized ws a c) (h₂ : Realized ws b c)
    (h₃ : Realized ws a d) (h₄ : Realized ws b d)
    (ha : a ≤ p) (hb : p ≤ b) (hc : c ≤ q) (hd : q ≤ d) : Realized ws p q := by
  obtain ⟨t,ht,he⟩ := between hc hd
  have h := mix (horizontal h₁ h₂ ha hb) (horizontal h₃ h₄ ha hb) ht
  rwa [he,show (1-t)*p+t*p=p by ring] at h

theorem triangle {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₀ : Realized ws 0 0) (h₁ : Realized ws (2/(3*b)) (2/3))
    (h₂ : Realized ws (2/(3*a)) (2/3)) (hp : 0 < p) (hq : q ≤ 2/3)
    (hl : a ≤ q/p) (hu : q/p ≤ b) : Realized ws p q := by
  have al := (le_div_iff₀ hp).mp hl
  have bl := (div_le_iff₀ hp).mp hu
  have h : 0 < q := (mul_pos ha hp).trans_le al
  have hr : Realized ws (2*p/(3*q)) (2/3) := by
    refine horizontal h₁ h₂ ?_ ?_
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
  have he := mix h₀ hr (show 3*q/2 ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
  convert he using 1
  · field_simp
    ring
  · ring

abbrev Grid := ℕ → ℕ
def entry (V : Grid) (i : ℕ) := min (V i) (V 3)
noncomputable def point (V : Grid) (i : ℕ) := (entry V i : ℝ) / V 3
def aligned (V : Grid) (w : ℕ) :=
  let v := fun j => entry V (site w j)
  Nat.beq (v 0+v 2) (2*v 1) && Nat.beq (v 1+v 3) (2*v 2)
def coincides (V : Grid) (i a : ℕ) := Nat.beq (entry V i * den a) (num a * V 3)
def checkVertex (ws : List ℕ) (V : Grid) (a b : ℕ) :=
  Nat.ble 1 (V 3) && Nat.beq (V 0) 0 && coincides V 1 a && coincides V 2 b &&
    ws.all (fun w => !(Nat.beq (tag w) 0) || aligned V w)

theorem vertex {V : Grid} {a b : ℕ} (h : checkVertex ws V a b = true) :
    Realized ws (val a) (val b) := by
  simp only [checkVertex,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hv,hz⟩,h₁⟩,h₂⟩,hh⟩ := h
  have hd : 0 < (V 3:ℝ) := Nat.cast_pos.mpr hv
  have coinc {i e : ℕ} (hc : coincides V i e = true) : point V i = val e := by
    have hn : entry V i * den e = num e * V 3 := Nat.beq_eq.mp hc
    apply (div_eq_div_iff hd.ne' (by unfold den; positivity : (den e:ℝ) ≠ 0)).mpr
    exact_mod_cast hn
  refine ⟨point V,?_,coinc h₁,coinc h₂,?_,?_,?_⟩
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

def Wedge (a b : ℕ) : Prop :=
  ∀ ⦃g : ℝ → ℝ⦄ ⦃A p r : ℝ⦄, Contacts.Profile g A p r → 1/3 ≤ r →
    val a ≤ (1-r)/p → (1-r)/p ≤ val b → A < 643563680620671/1000000000000000

theorem Wedge.merge {a b c d : ℕ} (l : Wedge a b) (h : Wedge c d)
    (join : Atlas.cmp c b = true) : Wedge a d := by
  intro g A p r H hr ha hd
  rcases le_total ((1-r)/p) (val b) with h' | h'
  · exact l H hr ha h'
  · exact h H hr ((cmp_sound join).trans h') hd

theorem wedge_check {a b : ℕ} (w : List ℕ) (u v : ℕ) (V₀ V₁ V₂ : Grid)
    (h₁ : 0 < val a) (h₂ : 0 < val b) (he₁ : val u = 2/(3*val b)) (he₂ : val v = 2/(3*val a))
    (ok : (total w).strict = true)
    (s : checkVertex w V₀ 0 0 = true)
    (m : checkVertex w V₁ u 562949953421314 = true)
    (n : checkVertex w V₂ v 562949953421314 = true) : Wedge a b := by
  have hh := vertex s
  have hm := vertex m
  have hn := vertex n
  have e : val 562949953421314 = 2/3 := by norm_num [val,num,den]
  rw [e,he₁] at hm
  rw [e,he₂] at hn
  rw [show val 0 = 0 by norm_num [val,num,den]] at hh
  intro g A p r H hr hl hu
  obtain ⟨_,f⟩ := triangle h₁ h₂ hh hm hn H.left (by linarith : 1-r ≤ 2/3) hl hu
  exact exclude H f ok

def Box (a b c d : ℕ) : Prop :=
  ∀ ⦃g : ℝ → ℝ⦄ ⦃A p r : ℝ⦄, Contacts.Profile g A p r →
    val a ≤ p → p ≤ val b → val c ≤ 1-r → 1-r ≤ val d →
    A < 643563680620671/1000000000000000

theorem box_check {a b c d : ℕ} (w : List ℕ) (V₀ V₁ V₂ V₃ : Grid)
    (ok : (total w).strict = true)
    (h₁ : checkVertex w V₀ a c = true) (h₂ : checkVertex w V₁ b c = true)
    (h₃ : checkVertex w V₂ a d = true) (h₄ : checkVertex w V₃ b d = true) :
    Box a b c d := by
  intro g A p r H ha hb hc hd
  obtain ⟨_,f⟩ := rectangle (vertex h₁) (vertex h₂) (vertex h₃) (vertex h₄) ha hb hc hd
  exact exclude H f ok
end Whitney.Successive.Sums

