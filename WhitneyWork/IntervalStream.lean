import WhitneyLean
import WhitneyWork.IntervalWide

/-! Integer coefficients on a finer grid. The check of the total
digit bound includes the coefficients of both sides of the identity. -/
open Set Whitney.Kryakin
open Finset
set_option exponentiation.threshold 512
namespace Whitney.Maximum.Flow.Node.Stream

def lane (i w : ℕ) := w <<< (416*i)
def unit (i : ℕ) : ℤ := ((1:ℕ) <<< (416*i) : ℕ)
def isum (p : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => isum p k + p k


def Represents (V : ℕ → ℝ) (N B : ℕ) (y : ℝ) : Prop :=
  ∃ c : ℕ → ℕ, (∀ i, c i ≤ B) ∧
    N = ∑ i ∈ range 8192, c i * (2^416)^i ∧
    y = ∑ i ∈ range 8192, (c i : ℝ) * V i

variable {V : ℕ → ℝ} {M N A B : ℕ} {x y : ℝ}

theorem Represents.zero (V : ℕ → ℝ) (B : ℕ) : Represents V 0 B 0 :=
  ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp, by simp⟩

theorem Represents.single (V : ℕ → ℝ) {i : ℕ} (hi : i < 8192) (w : ℕ) :
    Represents V (lane i w) w (w * V i) := by
  refine ⟨fun j => if i = j then w else 0, fun j => by dsimp only; split <;> omega, ?_, ?_⟩
  · simp [lane, Nat.shiftLeft_eq, pow_mul, ite_mul, hi]
  · simp [ite_mul, hi]

theorem Represents.add (h : Represents V M A x) (h' : Represents V N B y) :
    Represents V (M+N) (A+B) (x+y) := by
  obtain ⟨c, hc, hM, hx⟩ := h
  obtain ⟨d, hd, hN, hy⟩ := h'
  refine ⟨fun i => c i + d i, fun i => Nat.add_le_add (hc i) (hd i), ?_, ?_⟩
  · simp only [hM,hN,add_mul,sum_add_distrib]
  · simp only [hx,hy,Nat.cast_add,add_mul,sum_add_distrib]

theorem Represents.mono (h : Represents V M A x) (h' : A ≤ B) :
    Represents V M B x := by
  obtain ⟨c, hc, hM, hx⟩ := h
  exact ⟨c, fun i => (hc i).trans h', hM, hx⟩

theorem Represents.unique (h : Represents V M A x) (h' : Represents V N B y)
    (ha : A < 2^416) (hb : B < 2^416) (he : M = N) : x = y := by
  obtain ⟨c, hc, hM, hx⟩ := h
  obtain ⟨d, hd, hN, hy⟩ := h'
  rw [hx, hy]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 8191 := Nat.le_of_lt_succ (mem_range.mp hi)
  have ex := Kryakin.digit_sum (d := 8191) (show 0 < (2:ℕ)^416 by decide) c
    (fun j _ => (hc j).trans_lt ha) i hi'
  have ey := Kryakin.digit_sum (d := 8191) (show 0 < (2:ℕ)^416 by decide) d
    (fun j _ => (hd j).trans_lt hb) i hi'
  have e : c i = d i := by
    refine ex.symm.trans (Eq.trans ?_ ey)
    exact congrArg (fun z => Kryakin.digitAt (2^416) z i) (hM.symm.trans (he.trans hN))
  rw [e]

end Whitney.Maximum.Flow.Node.Stream
namespace Whitney.Maximum.Flow.Node.Stream
/-- Two unsigned packed vectors represent a signed identity. -/
def Lift (V : ℕ → ℝ) (s : ℤ) (b : ℕ) (u : ℝ) : Prop :=
  ∃ p q : ℕ, ∃ x y : ℝ, Represents V p b x ∧ Represents V q b y ∧
    s = (p:ℤ)-q ∧ u = x-y

variable {V : ℕ → ℝ} {a b : ℕ} {u v : ℝ} {p q : ℤ}

theorem Lift.tight (h : Lift V 0 b u) (hb : b < 2^416) : u = 0 := by
  obtain ⟨i,j,x,y,hx,hy,e,rfl⟩ := h
  exact sub_eq_zero.mpr (hx.unique hy hb hb (by omega))

theorem Lift.incB (h : Lift V p a u) (hb : a ≤ b) : Lift V p b u := by
  obtain ⟨i,j,x,y,hx,hy,e,f⟩ := h
  exact ⟨i,j,x,y,hx.mono hb,hy.mono hb,e,f⟩

theorem Lift.add (h : Lift V p a u) (g : Lift V q b v) :
    Lift V (p+q) (a+b) (u+v) := by
  obtain ⟨i,j,x,y,hx,hy,rfl,rfl⟩ := h
  obtain ⟨k,l,s,t,hs,ht,rfl,rfl⟩ := g
  exact ⟨_,_,_,_,hx.add hs,hy.add ht,by omega,by ring⟩

theorem Lift.neg (h : Lift V p a u) : Lift V (-p) a (-u) := by
  obtain ⟨i,j,x,y,hx,hy,rfl,rfl⟩ := h
  exact ⟨_,_,_,_,hy,hx,by omega,by ring⟩

theorem Lift.sub (h : Lift V p a u) (g : Lift V q b v) :
    Lift V (p-q) (a+b) (u-v) := by simpa only [sub_eq_add_neg] using h.add g.neg

theorem rep_mul {x : ℝ} (h : Represents V a b x) (t : ℕ) :
    Represents V (t*a) (t*b) (t*x) := by
  obtain ⟨c,hc,he,hf⟩ := h
  exact ⟨fun i => t*c i,fun i => Nat.mul_le_mul_left _ (hc i),
    by rw [he];simp only [mul_sum,mul_assoc],by rw [hf];simp only [mul_sum,Nat.cast_mul,mul_assoc]⟩

theorem Lift.nmul (h : Lift V p a u) (t : ℕ) :
    Lift V ((t:ℤ)*p) (t*a) ((t:ℝ)*u) := by
  obtain ⟨i,j,x,y,hx,hy,rfl,rfl⟩ := h
  exact ⟨_,_,_,_,rep_mul hx t,rep_mul hy t,by push_cast;ring,by ring⟩

theorem Lift.imul (h : Lift V p a u) (t : ℤ) :
    Lift V (t*p) (t.natAbs*a) ((t:ℝ)*u) := by
  cases t with
  | ofNat t => exact h.nmul t
  | negSucc t =>
    rw [show Int.negSucc t = -((t+1:ℕ):ℤ) by omega,Int.natAbs_neg,
      Int.natAbs_natCast,neg_mul,Int.cast_neg,Int.cast_natCast,neg_mul]
    exact (h.nmul (t+1)).neg

theorem Lift.unitVal (V : ℕ → ℝ) {i : ℕ} (hi : i < 8192) :
    Lift V (unit i) 1 (V i) := by
  exact ⟨_,_,_,_,Represents.single V hi 1,Represents.zero V 1,by simp [unit,lane],by simp⟩

theorem Lift.zero (V : ℕ → ℝ) : Lift V 0 0 0 :=
  ⟨_,_,_,_,Represents.zero V 0,Represents.zero V 0,by simp,by simp⟩

theorem Lift.sum {P : ℕ → ℤ} {X : ℕ → ℝ} {k b : ℕ}
    (h : ∀ i, i < k → Lift V (P i) b (X i)) :
    Lift V (isum P k) (k*b) (∑ i ∈ range k, X i) := by
  induction k with
  | zero => simpa [isum] using Lift.zero V
  | succ k ih =>
    rw [isum,Nat.succ_mul,sum_range_succ]
    exact (ih (fun _ hi => h _ (by omega))).add (h _ (by omega))

end Whitney.Maximum.Flow.Node.Stream
namespace Whitney.Maximum.Flow.Node.Stream

variable {n m k i j D : ℕ} {f : ℝ → ℝ}

def chord (_k D i j : ℕ) : ℤ :=
  if i = j then D * unit (if i=0 then 0 else 1)
  else ((D:ℤ) / ((j:ℤ)-i)) * (unit (j+2)-unit (i+2))

theorem chord_sound (H : Normalized n f) (hm : 0 < m) (hsize : m*n+2 < 8192)
    (hi : i ≤ m*n) (hj : j ≤ m*n) (hc : validCol k D i j = true) :
    Lift (value m k f) (chord k D i j) (2*D)
      (D * lineMean f (i/m) (j/m)) := by
  unfold chord validCol at *
  by_cases h : i = j
  · rw [ite_eq_left h] at hc ⊢
    subst j
    rw [lineMean_self]
    have hl := (Lift.unitVal (value m k f)
      (show (if i=0 then 0 else 1) < 8192 by split <;> decide)).nmul D
    have he : value m k f (if i=0 then 0 else 1)=f (i/m) := by
      rcases of_decide_eq_true hc with h|h
      · simp [h,value]
      · subst i
        split <;> simp_all [value]
    rw [he] at hl
    exact hl.incB (b := 2*D) (by omega)
  · rw [ite_eq_right h] at hc ⊢
    let r := (D:ℤ)/((j:ℤ)-i)
    have he : r*((j:ℤ)-i)=D := of_decide_eq_true hc
    have hb : r.natAbs ≤ D := by
      have hh : 1 ≤ ((j:ℤ)-i).natAbs := by omega
      have hs := Nat.le_mul_of_pos_right r.natAbs hh
      rwa [← Int.natAbs_mul,he,Int.natAbs_natCast] at hs
    have ht := ((Lift.unitVal (value m k f) (show j+2<8192 by omega)).sub
      (Lift.unitVal (value m k f) (show i+2<8192 by omega))).imul r
    rw [value_shift,value_shift,← mul_sub,← H.lineMean_mul (coord_mem hm hi) (coord_mem hm hj),
      ← mul_assoc (m:ℝ),← sub_div,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),← mul_assoc,
      show (r:ℝ)*(j-i)=(D:ℝ) by exact_mod_cast he] at ht
    exact ht.incB (b := 2*D) (by omega)

def checkCol (n m k D a h b s j : ℕ) : Bool :=
  decide (loc a h j ≤ m*n ∧ loc b s j ≤ m*n ∧ (n.choose j ≤ n.choose (n/2))) &&
    validCol k D (loc a h j) (loc b s j)

def code (n k D a h b s : ℕ) : ℤ :=
  isum (fun j => bin n j * chord k D (loc a h j) (loc b s j)) (n+1)

theorem unit_base (i : ℕ) : unit i = ((2:ℤ)^416)^i := by
  simp [unit,Nat.shiftLeft_eq,pow_mul]

theorem sum_form (p : ℕ → ℤ) (m : ℕ) : isum p m = ∑ j ∈ Finset.range m, p j := by
  induction m with
  | zero => simp [isum]
  | succ m ih => rw [isum,ih,Finset.sum_range_succ]

theorem code_step (n k D a h : ℕ) :
    code n k D a h (a+1) h = (D:ℤ)*(unit (a+3)-unit (a+2))*(1-unit h)^n := by
  have hc (j : ℕ) :
      chord k D (loc a h j) (loc (a+1) h j) =
        (D:ℤ)*(unit (a+3)-unit (a+2))*unit h^j := by
    have hu (c : ℕ) : unit (c+j*h) = unit c * unit h^j := by
      rw [unit_base,unit_base,unit_base,pow_add,mul_comm j h,pow_mul]
    rw [chord,loc,loc,ite_eq_right (by omega),
      show ((↑(a+1+j*h):ℤ)-↑(a+j*h))=1 by omega,Int.ediv_one,
      show a+1+j*h+2=a+3+j*h by omega,show a+j*h+2=a+2+j*h by omega,hu,hu]
    ring
  rw [code,sum_form,sub_eq_neg_add (1:ℤ),add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hc,bin,one_pow,mul_one,neg_eq_neg_one_mul,mul_pow]
  ring

def quick (n k D a h b s : ℕ) : ℤ :=
  if b=a+1 ∧ s=h then (D:ℤ)*(unit (a+3)-unit (a+2))*(1-unit h)^n
  else code n k D a h b s

theorem quick_eq (n k D a h b s : ℕ) : quick n k D a h b s = code n k D a h b s := by
  unfold quick
  split
  · next e => rw [e.1,e.2,code_step]
  · rfl


def charge (n D : ℕ) := (n+1)*(n.choose (n/2)*(2*D))

theorem row_sound {a b h s : ℕ} (H : Normalized n f)
    (hm : 0 < m) (hsize : m*n+2 < 8192)
    (hc : all (n+1) (checkCol n m k D a h b s) = true) :
    Lift (value m k f) (code n k D a h b s) (charge n D)
      (D * meanDifference n f (a/m) (h/m) (b/m) (s/m)) ∧
    |meanDifference n f (a/m) (h/m) (b/m) (s/m)| ≤ 1 := by
  have hh (j : ℕ) (hj : j ≤ n) := all_spec hc j (Nat.lt_succ_of_le hj)
  simp only [checkCol,Bool.and_eq_true,decide_eq_true_eq] at hh
  have eq (a h j : ℕ) : (a:ℝ)/m+j*((h:ℝ)/m) = (loc a h j : ℝ)/m := by
    simp [loc,add_div,mul_div_assoc]
  constructor
  · unfold meanDifference
    rw [Finset.mul_sum]
    refine Lift.sum (fun j hj => ?_)
    obtain ⟨⟨ha,hb,hj'⟩,hv⟩ := hh _ (Nat.le_of_lt_succ hj)
    have he := (chord_sound H hm hsize ha hb hv).imul (bin n j)
    have hz : (bin n j).natAbs = n.choose j := by simp [bin,Int.natAbs_mul]
    rw [hz,show (bin n j:ℝ)=(-1:ℝ)^j*(n.choose j:ℝ) by simp [bin] ] at he
    rw [eq,eq,mul_left_comm (D:ℝ)]
    exact he.incB (Nat.mul_le_mul_right _ hj')
  · refine H.meanDifference_bound (fun j hj => ?_) (fun j hj => ?_)
    · rw [eq]; exact coord_mem hm (hh j hj).1.1
    · rw [eq]; exact coord_mem hm (hh j hj).1.2.1

end Whitney.Maximum.Flow.Node.Stream
namespace Whitney.Maximum.Flow.Node.Stream

variable {n m k D : ℕ} {f : ℝ → ℝ}

structure Bill where
  key : ℤ
  size : ℕ
  cost : ℕ

def add (a b : Bill) : Bill := ⟨a.key+b.key,a.size+b.size,a.cost+b.cost⟩
def times (w : ℤ) (a : Bill) : Bill :=
  ⟨w*a.key,w.natAbs*a.size,w.natAbs*a.cost⟩

def Good (n m k : ℕ) (f : ℝ → ℝ) (x : Bill) : Prop :=
  ∃ v : ℝ, Lift (value m k f) x.key x.size v ∧ (scale m n:ℝ)*|v| ≤ x.cost

theorem Good.added {x y : Bill} (a : Good n m k f x) (b : Good n m k f y) :
    Good n m k f (add x y) := by
  obtain ⟨u,hu,ha⟩ := a
  obtain ⟨v,hv,hb⟩ := b
  refine ⟨_,hu.add hv,?_⟩
  simp only [add,Nat.cast_add]
  exact (mul_le_mul_of_nonneg_left (abs_add_le u v) (Nat.cast_nonneg _)).trans
    (by rw [mul_add];exact add_le_add ha hb)

theorem Good.multiplied {x : Bill} (a : Good n m k f x) (w : ℤ) :
    Good n m k f (times w x) := by
  obtain ⟨u,hu,ha⟩ := a
  refine ⟨_,hu.imul w,?_⟩
  simp only [times,Nat.cast_mul,abs_mul]
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)

def part (w i : ℕ) := (w >>> (13*i)) % 8192
def sample (w : ℕ) := (w >>> 52) % 2 == 0
def coeff (w : ℕ) : ℤ :=
  if (w >>> 53) % 2 = 0 then (w >>> 54 : ℕ) else -((w >>> 54 : ℕ) : ℤ)

def base (n m k D w : ℕ) : Bill :=
  if sample w then ⟨unit (part w 0),1,price n m (part w 0)⟩
  else ⟨quick n k D (part w 0) (part w 1) (part w 2) (part w 3),
        charge n D,scale m n * D⟩

theorem next_factors (m i n : ℕ) :
    factors m (i+m) (n+1) = -(i:ℤ) * factors m i n := by
  induction n with
  | zero => simp [factors]
  | succ n ih =>
    rw [factors,ih,factors]
    push_cast
    ring

theorem next_price (n m i : ℕ) (hn : 9 ≤ n) (hm : 0 < m) (hi : i+m ≤ m*n) :
    price n m (i+m+2) = price n m (i+2) * (i+m) / (m*n-i) := by
  have hp : i < m*n := by omega
  apply Nat.eq_div_of_mul_eq_right (by omega : m*n-i ≠ 0)
  cases n with
  | zero => omega
  | succ n =>
    simp only [price, show ¬ i+m+2 < 2 by omega,show ¬ i+2 < 2 by omega,
      ite_false,Nat.add_sub_cancel,next_factors,Int.natAbs_mul,
      Int.natAbs_neg,Int.natAbs_natCast]
    have e : ((m:ℤ) * (n+1)-i).natAbs = m*(n+1)-i := by
      have ht : (m:ℤ) * (n+1)-i = (↑(m*(n+1)-i:ℕ):ℤ) := by
        rw [Nat.cast_sub hp.le]; push_cast; rfl
      rw [ht,Int.natAbs_natCast]
    rw [show factors m i (n+1) = factors m i n * ((m:ℤ)*(n+1)-i) from rfl]
    rw [Int.natAbs_mul,e]
    ring

theorem all_prove {M : ℕ} {p : ℕ → Bool} (h : ∀ j < M, p j = true) : all M p = true := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [all,Bool.and_eq_true]
    exact ⟨h M (by omega),ih (fun j hj => h j (by omega))⟩

def ready (n m k D a h b s : ℕ) : Bool :=
  if b=a+1 ∧ s=h then decide (a+1+n*h ≤ m*n)
  else all (n+1) (checkCol n m k D a h b s)

theorem ready_ok {a b h s : ℕ} (hw : ready n m k D a h b s = true) :
    all (n+1) (checkCol n m k D a h b s) = true := by
  unfold ready at hw
  split at hw
  · next e =>
      obtain ⟨rfl,es⟩ := e
      subst s
      have ha := of_decide_eq_true hw
      apply all_prove
      intro j hj
      have he := Nat.mul_le_mul_right h (Nat.le_of_lt_succ hj)
      rw [checkCol,Bool.and_eq_true]
      constructor
      · apply decide_eq_true
        simp only [loc]; exact ⟨by omega,by omega,Nat.choose_le_middle _ _⟩
      simp only [loc, validCol,
        ite_eq_right (by omega : a+j*h ≠ a+1+j*h), show ((↑(a+1+j*h):ℤ)-↑(a+j*h))=1 by omega,
        Int.ediv_one, mul_one]
      exact decide_eq_true trivial
  · exact hw

def usable (n m k D w : ℕ) :=
  if sample w then decide (part w 0 ≤ m*n+2)
  else ready n m k D (part w 0) (part w 1) (part w 2) (part w 3)

theorem base_sound (H : Normalized n f) (hn : 9 ≤ n) (hm : 0 < m)
    (hsize : m*n+2 < 8192) (hk : k ≤ m*n) {w : ℕ} (hw : usable n m k D w = true) :
    Good n m k f (base n m k D w) := by
  unfold base usable at *
  by_cases h : sample w = true
  · rw [ite_eq_left h] at hw ⊢
    have hg := of_decide_eq_true hw
    exact ⟨_,Lift.unitVal _ (hg.trans_lt hsize),price_bound hn hm hk H hg⟩
  · rw [ite_eq_right h] at hw ⊢
    rw [quick_eq]
    obtain ⟨h₁,h₂⟩ := row_sound H hm hsize (ready_ok hw)
    refine ⟨_,h₁,?_⟩
    simp only [Nat.cast_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂) (Nat.cast_nonneg _)

def total (n m k D : ℕ) : List ℕ → Bill
  | [] => ⟨0,0,0⟩
  | w::ws => add (times (coeff w) (base n m k D w)) (total n m k D ws)

theorem total_sound (H : Normalized n f) (hn : 9 ≤ n) (hm : 0 < m)
    (hsize : m*n+2 < 8192) (hk : k ≤ m*n) {ws : List ℕ}
    (hw : ws.all (usable n m k D) = true) : Good n m k f (total n m k D ws) := by
  induction ws with
  | nil => exact ⟨_,Lift.zero _,by simp [total]⟩
  | cons w ws ih =>
    rw [List.all_cons,Bool.and_eq_true] at hw
    exact ((base_sound H hn hm hsize hk hw.1).multiplied _).added (ih hw.2)

def chain (n m : ℕ) : ℕ → ℕ → List ℤ → Bill
  | _,_,[] => ⟨0,0,0⟩
  | i,t,w::ws =>
      add (times w ⟨unit (i+2),1,t⟩) (chain n m (i+m) (t*(i+m)/(m*n-i)) ws)

theorem chain_good (H : Normalized n f) (hn : 9 ≤ n) (hm : 0 < m)
    (hsize : m*n+2 < 8192) (hk : k ≤ m*n) {i t : ℕ} {ws : List ℤ}
    (hi : i+m*ws.length ≤ m*n) (ht : t = price n m (i+2)) :
    Good n m k f (chain n m i t ws) := by
  induction ws generalizing i t with
  | nil => exact ⟨_,Lift.zero _,by simp [chain]⟩
  | cons w ws ih =>
    rw [List.length_cons,Nat.mul_succ] at hi
    have hu : i+2 ≤ m*n+2 := by omega
    subst t
    rw [chain]
    refine Good.added (Good.multiplied ?_ _) (ih (by omega) (next_price n m i hn hm (by omega)).symm)
    exact ⟨_,Lift.unitVal _ (hu.trans_lt hsize),price_bound hn hm hk H hu⟩

def series (n m : ℕ) : List (ℕ × List ℤ) → Bill
  | [] => ⟨0,0,0⟩
  | (i,ws)::ss => add (chain n m i (price n m (i+2)) ws) (series n m ss)

def readyS (n m : ℕ) (s : ℕ × List ℤ) := decide (s.1 + m*s.2.length ≤ m*n)

theorem series_good (H : Normalized n f) (hn : 9 ≤ n) (hm : 0 < m)
    (hsize : m*n+2 < 8192) (hk : k ≤ m*n) {ss : List (ℕ × List ℤ)}
    (hs : ss.all (readyS n m) = true) : Good n m k f (series n m ss) := by
  induction ss with
  | nil => exact ⟨_,Lift.zero _,by simp [series]⟩
  | cons a ss ih =>
    rcases a with ⟨i,ws⟩
    rw [List.all_cons,Bool.and_eq_true] at hs
    exact (chain_good H hn hm hsize hk (of_decide_eq_true hs.1) rfl).added (ih hs.2)

theorem Good.account {p : Bill} (h : Good n m k f p) {s b : ℕ} {z : ℤ} {y : ℝ}
    (hy : Lift (value m k f) z s y) (hz : p.key = z) (hs : p.size+s < 2^416)
    (hc : p.cost ≤ b) : (scale m n:ℝ)*|y| ≤ b := by
  obtain ⟨x,hx,he⟩ := h
  have hd := hx.sub hy
  rw [hz,sub_self] at hd
  rw [← sub_eq_zero.mp (hd.tight hs)]
  exact he.trans (by exact_mod_cast hc)

end Whitney.Maximum.Flow.Node.Stream
namespace Whitney.Maximum.Flow.Node.Stream

variable {ss : List (ℕ × List ℤ)} {n m k D X R B : ℕ} {f : ℝ → ℝ} {ws : List ℕ}

def pairKey (R X : ℕ) := (R:ℤ)*unit 1-(X:ℤ)*unit 0

def check (n m k D R X B : ℕ) (ws : List ℕ) (ss : List (ℕ × List ℤ)) :=
  let p := add (total n m k D ws) (series n m ss)
  decide (9 ≤ n ∧ 0 < m ∧ k ≤ m*n ∧ m*n+2 < 8192 ∧ 0 < R) &&
  ws.all (usable n m k D) && ss.all (readyS n m) &&
  decide (p.key=pairKey R X ∧ p.size+(R+X)<2^416 ∧
    1000000*p.cost ≤ scale m n*(R*B+1000000*X))

theorem check_sound (h : check n m k D R X B ws ss = true) (H : Normalized n f) :
    |(R:ℝ)*f (k/m)-X*f 0| ≤ R*((B:ℝ)/1000000)+X := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn,hm,hk,hl,hR⟩,hw⟩,hw'⟩,hz,hs,hc⟩ := h
  let V := value m k f
  have hv := ((Lift.unitVal V (show 1<8192 by decide)).nmul R).sub
    ((Lift.unitVal V (show 0<8192 by decide)).nmul X)
  have hsub : Lift V (pairKey R X) (R+X) ((R:ℝ)*f (k/m)-X*f 0) := by
    simpa [V,value,pairKey] using hv
  have he := ((total_sound H hn hm hl hk hw).added (series_good H hn hm hl hk hw')).account hsub hz hs le_rfl
  have hu : 1000000*((add (total n m k D ws) (series n m ss)).cost:ℝ) ≤
      (scale m n:ℝ)*(R*(B:ℝ)+1000000*X) := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < scale m n by exact_mod_cast scale_pos hm n)
  linarith only [he,hu]

theorem check_pair (h : check n m k D R X B ws ss = true) (hh : below n m k R X = true) :
    Site n (k/m) ((B:ℝ)/1000000) := by
  intro g H
  have e := check_sound h H
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn,hm,_,_,hp⟩,_⟩,_⟩,_⟩ := h
  have hs := below_phi hn hm hh
  have hu := uniform (by omega : 0 < n) H (show (0:ℝ) ∈ Icc (0:ℝ) n from ⟨le_rfl,by positivity⟩)
  have hc := mul_le_of_le_one_right (sub_nonneg.mpr hs) hu
  rw [← abs_of_nonneg (sub_nonneg.mpr hs),← abs_mul,abs_of_nonneg (sub_nonneg.mpr hs)] at hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < R by positivity)
  rw [← abs_of_pos (show (0:ℝ) < R by positivity),← abs_mul,abs_of_pos (show (0:ℝ) < R by positivity)]
  rw [abs_le] at hc e ⊢
  constructor <;> linarith only [e,hc]

end Whitney.Maximum.Flow.Node.Stream

