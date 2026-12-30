import WhitneyLean
import WhitneyWork.MaximumCover5
import WhitneyWork.MaximumCover6
import WhitneyWork.MaximumCover7
import WhitneyWork.MaximumCover8

/-! Margins on the left and right of a pair of contacts. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

open Mesh
variable {n x b : ℕ} {f : ℝ → ℝ} {T p q r : ℝ}

theorem Signal.reverse (H : Signal n f T) {c : ℝ} (hc : |c| = 1) :
    Signal n (fun t => c*f (T-t)) T := by
  simpa only [neg_one_mul,neg_add_eq_sub] using H.change hc (-1) T T
    (by intro t ht; constructor <;> linarith [ht.1,ht.2])

theorem mesh_pair {M : ℕ} (hn : n ≤ 8) (hs : M < 1023)
    (hv : (⟨1,M,x,b,1023,1023⟩ : Mesh).Verified n)
    (H : Signal n f T) (ht : M ≤ T) (hx : f x = 1) (hb : f b = -1) : False := by
  apply impossible hv hn H (u := 1) (v := 1) zero_le_one le_rfl le_rfl (by simp) (by simp)
  · simpa [nodeAt,Nat.mod_one] using ht
  · simpa [nodeAt,Nat.mod_one] using hx
  · simpa [nodeAt,Nat.mod_one] using hb
  · exact fun h => (hs.not_ge h).elim
  · exact fun h => (hs.not_ge h).elim

theorem not_short (hn : 5 ≤ n) (hu : n ≤ 8)
    (H : Signal n f T) (h₀ : f 0 = 1) (h₁ : f 1 = -1) : T < limit n := by
  by_contra! h
  have he : (⟨1,2*limit n,0,2,1023,1023⟩ : Mesh).Verified n := by
    interval_cases n
    · exact m5_900
    · exact m6_510
    · exact m7_652
    · exact m8_442
  have hs : 2*limit n < 1023 := by interval_cases n <;> decide
  apply mesh_pair hu hs he (H.stretch (show (0:ℝ) < 2 by norm_num))
  · push_cast;linarith
  · simpa using h₀
  · norm_num [h₁]

theorem separated (hn : n ≤ 8) (_hx : 0 < x) (hb : 0 < b) (hs : 2*x+b < 1023)
    (hv : (⟨1,2*x+b,x,x+b,1023,1023⟩ : Mesh).Verified n)
    (H : Signal n f T) (hp : f p = 1) (hq : f q = -1) (ho : p < q)
    (he : p ≤ T-q) : (x:ℝ)*(q-p) > b*p := by
  by_contra! hl
  have hb' : (0:ℝ) < b := by positivity
  let d := (q-p)/b
  have hd : 0 < d := div_pos (by linarith) hb'
  have e : d*b = q-p := div_mul_cancel₀ _ hb'.ne'
  have h₁ : d*x ≤ p := by
    apply le_of_mul_le_mul_right _ hb'
    nlinarith only [hl,congrArg (fun z : ℝ => z*x) e]
  have hc := H.change (c := 1) (by simp) d (p-d*x) (2*x+b) (by
    intro t ht
    constructor
    · linarith [mul_nonneg hd.le ht.1]
    · linarith [mul_le_mul_of_nonneg_left ht.2 hd.le])
  apply mesh_pair hn hs hv hc (by push_cast; exact le_rfl)
  · rw [show d*x+(p-d*x)=p by ring,hp,one_mul]
  · push_cast
    rw [show d*(x+b)+(p-d*x)=q by linarith,hq,one_mul]

theorem wide (hn : 5 ≤ n) (hu : n ≤ 8) (H : Signal n f T)
    (hp : f p = 1) (hq : f q = -1) (ho : p < q) (he : p ≤ T-q) :
    alpha n * p < 18*q := by
  interval_cases n
  · have := separated (by decide) (x := 4) (b := 2) (by decide) (by decide) (by decide)
      m5_885 H hp hq ho he
    norm_num [alpha] at *;linarith
  · have := separated (by decide) (x := 14) (b := 7) (by decide) (by decide) (by decide)
      m6_498 H hp hq ho he
    norm_num [alpha] at *;linarith
  · have := separated (by decide) (x := 6) (b := 3) (by decide) (by decide) (by decide)
      m7_639 H hp hq ho he
    norm_num [alpha] at *;linarith
  · have := separated (by decide) (x := 18) (b := 7) (by decide) (by decide) (by decide)
      m8_431 H hp hq ho he
    norm_num [alpha] at *;linarith

theorem middle8 {j : ℕ} (hj : j < 15) :
    (⟨2,140,40,41+2*j,100,1023⟩ : Mesh).Verified 8 := by
  interval_cases j
  · exact m8_416
  · exact m8_417
  · exact m8_423
  · exact m8_424
  · exact m8_425
  · exact m8_426
  · exact m8_427
  · exact m8_428
  · exact m8_429
  · exact m8_430
  · exact m8_418
  · exact m8_419
  · exact m8_420
  · exact m8_421
  · exact m8_422

theorem middle_exclude (H : Signal 8 f 70) (hp : f 20 = 1) (hq : f q = -1) (hr : f 50 = 1)
    (hl : 20 ≤ q) (hu : q ≤ 35) : False := by
  obtain ⟨j,hj,hj₁,hj₂⟩ : ∃ j : ℕ, j < 15 ∧ (20:ℝ)+j ≤ q ∧ q ≤ 21+j := by
    rcases lt_or_eq_of_le hu with h|h
    · refine ⟨⌊q-20⌋₊,(Nat.floor_lt (by linarith)).mpr (by push_cast;linarith),?_,?_⟩
      · linarith [Nat.floor_le (show 0 ≤ q-20 by linarith)]
      · linarith [Nat.lt_floor_add_one (q-20)]
    · exact ⟨14,by decide,by norm_num;linarith,by norm_num;linarith⟩
  let u := q-(20+j)
  apply impossible (middle8 hj) (by decide) H (u := u) (v := 1)
    (by unfold u;linarith) (by unfold u;linarith) le_rfl (by simp) (by simp)
  · norm_num [nodeAt]
  · norm_num [nodeAt,hp]
  · change f (nodeAt 2 u 1 (41+2*j)) = -1
    rw [show 41+2*j = 2*(20+j)+1 by ring,node_at (by decide) _ (by decide)]
    norm_num [u,hq]
  · norm_num [nodeAt,hr]
  · norm_num

theorem triple8 (H : Signal 8 f T) (hp : f p = -1) (hq : f q = 1) (hr : f r = -1)
    (h₁ : p < q) (h₂ : q < r) (ht : p ≤ T-r) : 5*p < 2*r := by
  by_contra! h
  let d := (r-p)/30
  have hd : 0 < d := by unfold d;linarith
  have e : 30*d = r-p := by unfold d;ring
  have G := H.change (c := -1) (by norm_num) d (p-d*20) 70 (by
    intro t ht'
    constructor <;> linarith [mul_nonneg hd.le ht'.1,mul_le_mul_of_nonneg_left ht'.2 hd.le])
  let y := (q-p)/d+20
  have hy : d*y = q-p+d*20 := by unfold y;field_simp
  have hl : 20 ≤ y := le_of_mul_le_mul_left (by linarith) hd
  have hu : y ≤ 50 := le_of_mul_le_mul_left (by linarith) hd
  have hx : -1*f (d*20+(p-d*20)) = 1 := by rw [show d*20+(p-d*20)=p by ring,hp];norm_num
  have hz : -1*f (d*50+(p-d*20)) = 1 := by rw [show d*50+(p-d*20)=r by linarith,hr];norm_num
  have hw : -1*f (d*y+(p-d*20)) = -1 := by rw [show d*y+(p-d*20)=q by linarith,hq];norm_num
  rcases le_total y 35 with ht'|ht'
  · exact middle_exclude G hx hw hz hl ht'
  · apply middle_exclude (G.reverse (c := 1) (by simp)) (q := 70-y) _ _ _ (by linarith) (by linarith)
    · rw [one_mul,show (70:ℝ)-20=50 by norm_num];exact hz
    · rw [one_mul,sub_sub_cancel];exact hw
    · rw [one_mul,show (70:ℝ)-50=20 by norm_num];exact hx

end Whitney.Maximum
