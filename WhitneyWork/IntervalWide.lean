import WhitneyLean
import WhitneyWork.IntervalRemainderTest

/-! For the larger orders use the central binomial coefficient as the
bound for each column. The last test still controls the entire sum of
the digit bounds, including the terms of the quadrature. -/
open Set MeasureTheory Whitney.Kryakin
open scoped Interval
namespace Whitney.Maximum.Flow.Node.Wide

variable {n m k D X R B W h E : ℕ} {f : ℝ → ℝ} {ws : List ℕ}
    {data : List (ℕ × ℕ)}

def checkCol (n m k D a h b s j : ℕ) : Bool :=
  decide (loc a h j ≤ m*n ∧ loc b s j ≤ m*n ∧ (n.choose j ≤ n.choose (n/2))) &&
    validCol k D (loc a h j) (loc b s j)

def charge (n D : ℕ) := (n+1)*(n.choose (n/2)*(2*D))

theorem row_sound {a b h s : ℕ} (H : Normalized n f)
    (hm : 0 < m) (hsize : m*n+2 < 1024)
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

def base (n m k D w : ℕ) : Bill :=
  if sample w then ⟨unit (part w 0),1,price n m (part w 0)⟩
  else ⟨code n k D (part w 0) (part w 1) (part w 2) (part w 3),
        charge n D,scale m n * D⟩

def usable (n m k D w : ℕ) :=
  if sample w then decide (part w 0 ≤ m*n+2)
  else all (n+1) (checkCol n m k D (part w 0) (part w 1) (part w 2) (part w 3))

theorem base_sound (H : Normalized n f) (hn : 9 ≤ n) (hm : 0 < m)
    (hsize : m*n+2 < 1024) (hk : k ≤ m*n) {w : ℕ} (hw : usable n m k D w = true) :
    Good n m k f (base n m k D w) := by
  unfold base usable at *
  by_cases h : sample w = true
  · rw [ite_eq_left h] at hw ⊢
    have hg := of_decide_eq_true hw
    exact ⟨_,Lift.unitVal _ (hg.trans_lt hsize),price_bound hn hm hk H hg⟩
  · rw [ite_eq_right h] at hw ⊢
    obtain ⟨h₁,h₂⟩ := row_sound H hm hsize hw
    refine ⟨_,h₁,?_⟩
    simp only [Nat.cast_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂) (Nat.cast_nonneg _)

def total (n m k D : ℕ) : List ℕ → Bill
  | [] => ⟨0,0,0⟩
  | w::ws => add (times (coeff w) (base n m k D w)) (total n m k D ws)

theorem total_sound (H : Normalized n f) (hn : 9 ≤ n) (hm : 0 < m)
    (hsize : m*n+2 < 1024) (hk : k ≤ m*n) {ws : List ℕ}
    (hw : ws.all (usable n m k D) = true) : Good n m k f (total n m k D ws) := by
  induction ws with
  | nil => exact ⟨_,Lift.zero _,by simp [total]⟩
  | cons w ws ih =>
    rw [List.all_cons,Bool.and_eq_true] at hw
    exact ((base_sound H hn hm hsize hk hw.1).multiplied _).added (ih hw.2)

def check (n m k D R X B : ℕ) (ws : List ℕ) :=
  let p := total n m k D ws
  decide (9 ≤ n ∧ 0 < m ∧ k ≤ m*n ∧ m*n+2 < 1024 ∧ 0 < R) &&
  ws.all (usable n m k D) &&
  decide (p.key=pairKey R X ∧ p.size+(R+X)<2^128 ∧
    1000000*p.cost ≤ scale m n*(R*B+1000000*X))

theorem check_sound (h : check n m k D R X B ws = true) (H : Normalized n f) :
    |(R:ℝ)*f (k/m)-X*f 0| ≤ R*((B:ℝ)/1000000)+X := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn,hm,hk,hl,hR⟩,hw⟩,hz,hs,hc⟩ := h
  let V := value m k f
  have hv := ((Lift.unitVal V (show 1<1024 by decide)).nmul R).sub
    ((Lift.unitVal V (show 0<1024 by decide)).nmul X)
  have hsub : Lift V (pairKey R X) (R+X) ((R:ℝ)*f (k/m)-X*f 0) := by
    simpa [V,value,pairKey] using hv
  have he := (total_sound H hn hm hl hk hw).account hsub hz hs le_rfl
  have hu : 1000000*((total n m k D ws).cost:ℝ) ≤
      (scale m n:ℝ)*(R*(B:ℝ)+1000000*X) := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < scale m n by exact_mod_cast scale_pos hm n)
  linarith only [he,hu]

theorem check_pair (h : check n m k D R X B ws = true) (hh : below n m k R X = true) :
    Site n (k/m) ((B:ℝ)/1000000) := by
  intro g H
  have e := check_sound h H
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn,hm,_,_,hp⟩,_⟩,_⟩ := h
  have hs := below_phi hn hm hh
  have hu := uniform (by omega : 0 < n) H (show (0:ℝ) ∈ Icc (0:ℝ) n from ⟨le_rfl,by positivity⟩)
  have hc := mul_le_of_le_one_right (sub_nonneg.mpr hs) hu
  rw [← abs_of_nonneg (sub_nonneg.mpr hs),← abs_mul,abs_of_nonneg (sub_nonneg.mpr hs)] at hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < R by positivity)
  rw [← abs_of_pos (show (0:ℝ) < R by positivity),← abs_mul,abs_of_pos (show (0:ℝ) < R by positivity)]
  rw [abs_le] at hc e ⊢
  constructor <;> linarith only [e,hc]

def knotsOK (n m k D : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | h, _::t => all (n+1) (checkCol n m k D 0 h 0 (h+1)) && knotsOK n m k D (h+1) t

def gridSize (n D : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (M,_)::t => M*charge n D+gridSize n D t

theorem grid_lift (H : Normalized n f) (hm : 0 < m) (hsize : m*n+2 < 1024)
    (hh : knotsOK n m k D h data = true) :
    Lift (value m k f) (gridCode n k D h data) (gridSize n D data)
      (D*approx n m f h data) := by
  induction data generalizing h with
  | nil => rw [approx,mul_zero];exact Lift.zero _
  | cons p data ih =>
    obtain ⟨M,w⟩ := p
    rw [knotsOK,Bool.and_eq_true] at hh
    have hg := ((row_sound H hm hsize hh.1).1.nmul M).add (ih hh.2)
    rw [Nat.cast_zero,zero_div,mul_left_comm (M:ℝ),← mul_add] at hg
    exact hg

def testRem (n m k D W X E B : ℕ) (data : List (ℕ × ℕ)) (ws : List ℕ) :=
  let p := total n m k D ws
  let R := D*W
  decide (9 ≤ n ∧ 0 < k ∧ k+data.length = m ∧ m*n+2 < 1024 ∧ 0 < R) &&
  below n m k R X && above n m k R (X+1) &&
  ws.all (usable n m k D) && knotsOK n m k D k data &&
  decide (p.key=pairKey R X + gridCode n k D k data ∧
    p.size+(R+X+gridSize n D data)<2^128 ∧
    1000000*(64*p.cost+scale m n*(D*E+64)) ≤ 64*scale m n*R*B)

theorem remainder_node {n m k D X B W E : ℕ} {ws : List ℕ} {data : List (ℕ × ℕ)}
    (ht : testRem n m k D W X E B data ws = true) (he : errors n k W E data = true) :
    RSite n (k/m) ((B:ℝ)/1000000) := by
  intro f H
  simp only [testRem,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨hn,hk,hl,hsize,hR⟩,h₀⟩,h₁⟩,hw⟩,hh⟩,hz,hs,hc⟩ := ht
  have hm : 0 < m := by omega
  have hk' : k ≤ m*n := le_trans (by omega : k ≤ m) (Nat.le_mul_of_pos_right _ (by omega))
  let V := value m k f
  have hv := ((Lift.unitVal V (show 1<1024 by decide)).nmul (D*W)).sub
    ((Lift.unitVal V (show 0<1024 by decide)).nmul X)
  have hsub : Lift V (pairKey (D*W) X) (D*W+X) ((D:ℝ)*W*f (k/m)-X*f 0) := by
    simpa [V,value,pairKey] using hv
  have hi := hsub.add (grid_lift H hm hsize hh)
  have hp := (total_sound H hn hm hsize hk' hw).account hi hz hs le_rfl
  have hcost : 1000000*(64*((total n m k D ws).cost:ℝ)+(scale m n:ℝ)*(D*(E:ℝ)+64))
      ≤ 64*(scale m n:ℝ)*(D*W)*B := by exact_mod_cast hc
  have δ := discrepancy H hn hk hl he h₀ h₁
  have hr : 0 < (D:ℝ)*W := by exact_mod_cast hR
  have hm' : (0:ℝ) < scale m n := by exact_mod_cast scale_pos hm n
  let z := (D:ℝ)*W*f (k/m)-X*f 0+D*approx n m f k data
  let y := (D:ℝ)*W*rem n f (k/m)
  have ht := abs_add_le (y-z) z
  rw [sub_add_cancel] at ht
  have hc' := mul_le_mul_of_nonneg_left (ht.trans (add_le_add_left δ _)) hm'.le
  apply le_of_mul_le_mul_left _ hr
  rw [← abs_of_pos hr,← abs_mul,abs_of_pos hr]
  apply le_of_mul_le_mul_left _ hm'
  exact hc'.trans (by linarith only [hcost,hp])

end Whitney.Maximum.Flow.Node.Wide
