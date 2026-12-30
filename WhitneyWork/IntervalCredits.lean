import WhitneyLean
import WhitneyWork.IntervalDirect

/-! A bound is indexed by a rectangular box in (p,q,y), with q = 1-r.
Its last field is a lower estimate for 10^12 times (A+g(y)).
When used after reflection the box is tested at (1-q,1-p,1-y). -/
namespace Whitney.Successive.Sums.Rounded
open Atlas Set Whitney.Maximum.Mesh
noncomputable section

def coord (b j : ℕ) : ℕ := (b >>> (96*j)) % 79228162514264337593543950336
def height (b : ℕ) := b >>> 576
def scale : ℕ := 1000000000000
def rangeAt (b j : ℕ) (x : ℝ) :=
  x ∈ Icc (val (coord b j)) (val (coord b (j+1)))
def Within (b : ℕ) (p q y : ℝ) :=
  rangeAt b 0 p ∧ rangeAt b 2 q ∧ rangeAt b 4 y
def Fact (b : ℕ) := ∀ ⦃g : ℝ → ℝ⦄ ⦃A p r y : ℝ⦄, Contacts.Profile g A p r →
    target ≤ A → Within b p (1-r) y → (height b:ℝ) ≤ scale*(A+g y)

/-- One word gives a label, a direction, an integer weight and the
index of a previously established pointwise bound. -/
def key (w : ℕ) := w >>> 64
def index (w : ℕ) := w % 4096
def reverse (w : ℕ) := Nat.beq ((w >>> 12)%2) 1
def charge (w : ℕ) := (w >>> 13) % 2251799813685248

def active (w : ℕ) (X : ℕ → ℝ) :=
  if reverse w then Within (key w) (1-X 2) (1-X 1) (1-X (index w))
  else Within (key w) (X 1) (X 2) (X (index w))

def Gains (cs : List ℕ) := ∀ w ∈ cs, Fact (key w)
def unitRow (w : ℕ) : Balance :=
  ⟨if reverse w then unit (index w) else -unit (index w),1,0,1⟩
def fee : List ℕ → ℕ
  | [] => 0
  | w :: cs => charge w * height (key w) + fee cs
def joint (a : Balance) : List ℕ → Balance
  | [] => a
  | w :: cs => ((unitRow w).scale (charge w)).add (joint a cs)

variable {ws cs : List ℕ} {X g : ℕ → ℝ} {f : ℝ → ℝ} {A p r : ℝ}

theorem worth {w : ℕ} (H : Contacts.Profile f A p r) (ht : target ≤ A)
    (F : Frame ws X p (1-r)) (d : Fact (key w)) (hw : active w X) :
    ∃ z, Lift (f ∘ X) (unitRow w).code 1 z ∧
        (scale:ℝ)*z + height (key w) ≤ scale*A := by
  have E := Lift.unitVal (f ∘ X) (Nat.mod_lt w (by decide : 0 < 4096))
  change Lift (f ∘ X) (unit (index w)) 1 (f (X (index w))) at E
  unfold active at hw
  rw [F.first,F.second,sub_sub_cancel] at hw
  by_cases hv : reverse w = true
  · simp [hv] at hw
    have e : (height (key w):ℝ) ≤ scale*(A + -f (1-(1-X (index w)))) := d (g := fun u => -f (1-u)) (y := 1-X (index w)) H.reflect ht hw
    rw [sub_sub_cancel] at e
    exact ⟨f (X (index w)),by simpa [unitRow,hv] using E,by linarith only [e]⟩
  · simp [hv] at hw
    have e := d H ht hw
    refine ⟨-f (X (index w)),?_,by linarith only [e]⟩
    simpa [unitRow,hv] using E.neg

theorem whole (H : Contacts.Profile f A p r) (ht : target ≤ A)
    (F : Frame ws X p (1-r)) (proved : Gains cs) (inc : ∀ w ∈ cs, active w X) :
    ∃ z, Lift (f ∘ X) (joint (total ws) cs).code (joint (total ws) cs).bound z ∧
      (scale:ℝ)*z + fee cs ≤ scale*((joint (total ws) cs).cost +
        (joint (total ws) cs).slope*A) := by
  induction cs with
  | nil =>
    obtain ⟨z,h,k⟩ := valid_total H H.second F
    exact ⟨z,h,by simpa [joint,fee] using mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α := ℝ) scale)⟩
  | cons w cs ih =>
    obtain ⟨x,hx,ex⟩ := worth H ht F (proved w (by simp)) (inc w (by simp))
    obtain ⟨y,hy,ey⟩ := ih (fun i hi => proved i (List.mem_cons_of_mem _ hi))
      (fun i hi => inc i (List.mem_cons_of_mem _ hi))
    refine ⟨_,(hx.nmul (charge w)).add hy,?_⟩
    have e := mul_le_mul_of_nonneg_left ex (Nat.cast_nonneg (α := ℝ) (charge w))
    simp only [fee,joint,Balance.add,Balance.scale,unitRow,Nat.cast_add,Nat.cast_mul,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one,Nat.cast_zero]
    linarith only [e,ey]

def enough (a : Balance) (β d c : ℕ) :=
   decide (a.code + (β:ℤ)*unit 4 = 0) && Nat.ble (a.bound+β+1) (2^80) &&
   decide (a.slope ≤ (β:ℤ)) &&
   decide ((a.cost:ℤ)*1000000000000 + (β:ℤ)*d <
     (β-a.slope)*643570000000 + (c:ℤ))

theorem conclude {β d : ℕ} {a : Balance} {c : ℕ} {z : ℝ}
    (ht : target ≤ A) (h : Lift g a.code a.bound z)
    (hcost : (scale:ℝ)*z+c ≤ scale*(a.cost+a.slope*A))
    (ok : enough a β d c = true) :
    (d:ℝ) < scale*(A+g 4) ∧ 0 < β := by
  simp only [enough,Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq] at ok
  obtain ⟨⟨⟨zero,size⟩,slope⟩,strict⟩ := ok
  have row := h.add ((Lift.unitVal g (by decide : 4 < 4096)).nmul β)
  rw [zero,mul_one] at row
  have hz := row.tight size
  have hs : (a.slope:ℝ) ≤ β := by exact_mod_cast slope
  have he : (a.cost:ℝ)*1000000000000 + (β:ℝ)*d <
      (β-(a.slope:ℝ))*643570000000 + (c:ℝ) := by exact_mod_cast strict
  have h₁ := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hs)
  norm_num [scale,target] at hcost h₁ ⊢
  have hh : (β:ℝ)*d < β*(1000000000000*(A+g 4)) := by
    linarith only [hcost,he,h₁,hz]
  have hb : 0 < β := Nat.pos_of_ne_zero (by intro hβ; simp [hβ] at hh)
  exact ⟨lt_of_mul_lt_mul_left hh (Nat.cast_nonneg _),hb⟩

end
end Whitney.Successive.Sums.Rounded
