import WhitneyLean
import WhitneyWork.SuccessiveEstimates

/-! Closed regions for the two outer lengths.  The entries of a book
are four rational endpoints, in the order of the final sums. -/
namespace Whitney.Successive.Atlas

def num (x : ℕ) := x >>> 48
def den (x : ℕ) := x % 281474976710656 + 1
noncomputable def val (x : ℕ) : ℝ := (num x:ℝ) / den x
def cmp (x y : ℕ) := Nat.ble (num x * den y) (num y * den x)

theorem cmp_sound {x y : ℕ} (h : cmp x y = true) : val x ≤ val y := by
  have he : num x * den y ≤ num y * den x := Nat.ble_eq.mp h
  have h₁ : 0 < (den x:ℝ) := by unfold den; positivity
  have h₂ : 0 < (den y:ℝ) := by unfold den; positivity
  apply (div_le_div_iff₀ h₁ h₂).mpr
  exact_mod_cast he

abbrev Book := ℕ → ℕ
def atPos (B : Book) (i j : ℕ) := (B i >>> (96*j)) % 79228162514264337593543950336

def inside (B : Book) (i : ℕ) (p r : ℝ) :=
  val (atPos B i 0) ≤ p ∧ p ≤ val (atPos B i 1) ∧
  val (atPos B i 2) ≤ r ∧ r ≤ val (atPos B i 3)

inductive Tree where
  | leaf (i : ℕ)
  | vertical (m : ℕ) (s t : Tree)
  | horizontal (m : ℕ) (s t : Tree)

def check (B : Book) (l u : ℕ) : Tree → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf i, a,b,c,d =>
    Nat.ble l i && Nat.ble (i+1) u &&
    cmp (atPos B i 0) a &&
    (cmp b (atPos B i 1) || cmp d (atPos B i 1)) &&
    (cmp (atPos B i 2) c || cmp (atPos B i 2) a) &&
    cmp d (atPos B i 3)
  | .vertical m s t,a,b,c,d => check B l u s a m c d && check B l u t m b c d
  | .horizontal m s t,a,b,c,d => check B l u s a b c m && check B l u t a b m d

theorem hits {B : Book} {l u : ℕ} (tree : Tree) {a b c d : ℕ}
    (h : check B l u tree a b c d = true)
    {p r : ℝ} (pr : p ≤ r) (ha : val a ≤ p) (hb : p ≤ val b)
    (hc : val c ≤ r) (hd : r ≤ val d) :
    ∃ i, l ≤ i ∧ i < u ∧ inside B i p r := by
  induction tree generalizing a b c d with
  | leaf i =>
    simp only [check, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
    refine ⟨i,Nat.ble_eq.mp h₁,Nat.ble_eq.mp h₂,(cmp_sound h₃).trans ha,
      ?_,?_,hd.trans (cmp_sound h₆)⟩
    · rcases h₄ with q | q
      · exact hb.trans (cmp_sound q)
      · exact pr.trans (hd.trans (cmp_sound q))
    · rcases h₅ with q | q
      · exact (cmp_sound q).trans hc
      · exact (cmp_sound q).trans (ha.trans pr)
  | vertical m s t hs ht =>
    rw [check,Bool.and_eq_true] at h
    rcases le_total p (val m) with h' | h'
    · exact hs h.1 ha h' hc hd
    · exact ht h.2 h' hb hc hd
  | horizontal m s t hs ht =>
    rw [check,Bool.and_eq_true] at h
    rcases le_total r (val m) with h' | h'
    · exact hs h.1 ha hb hc h'
    · exact ht h.2 ha hb h' hd

def edge : ℕ := 281474976712476
def third : ℕ := 281474976710658
def lowRatio : ℕ := 562949953421312
def highRatio : ℕ := 358036170375954432

def region (B : Book) (i : ℕ) (p r : ℝ) :=
  if 1 ≤ i ∧ i < 34 then 0 < p ∧ 1/3 ≤ r ∧ r ≤ 1 ∧ inside B i 0 ((1-r)/p)
  else inside B i p r

def Complete (B : Book) := ∀ p r : ℝ, 0 < p → p ≤ r → 2*p < 1-r →
  ∃ i, i < 6454 ∧ region B i p r

theorem full {B : Book} {s t : Tree}
    (h₀ : check B 0 1 (.leaf 0) 0 edge 0 281474976710656 = true)
    (hs : check B 1 34 s 0 0 lowRatio highRatio = true)
    (ht : check B 34 6454 t edge third edge third = true) : Complete B := by
  have v0 : val 0 = 0 := by norm_num [val,num,den]
  have v1 : val 281474976710656 = 1 := by norm_num [val,num,den]
  have v2 : val lowRatio = 2 := by norm_num [val,num,den,lowRatio]
  have v3 : val highRatio = 1272 := by norm_num [val,num,den,highRatio]
  have v4 : val edge = 1 / 1821 := by norm_num [val,num,den,edge]
  have v5 : val third = 1 / 3 := by norm_num [val,num,den,third]
  intro p r hp pr h
  by_cases he : p ≤ 1/1821
  · obtain ⟨i,_,hi,hh⟩ := hits _ h₀ pr (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨i,by omega,by unfold region; split <;> omega⟩
  rcases le_total r (1/3) with hr | hr
  · obtain ⟨i,hl,hi,hh⟩ := hits _ ht pr (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨i,hi,by unfold region; split <;> omega⟩
  · have hy : 2 ≤ (1-r)/p := (le_div_iff₀ hp).mpr h.le
    have hz : (1-r)/p ≤ 1272 := (div_le_iff₀ hp).mpr (by linarith)
    obtain ⟨i,hl,hi,hh⟩ := hits _ hs (show (0:ℝ) ≤ (1-r)/p by linarith)
      v0.le v0.ge (by rwa [v2]) (by rwa [v3])
    refine ⟨i,by omega,?_⟩
    simp only [region,hl,hi, and_self, ↓reduceIte]
    exact ⟨hp,hr,by linarith,hh⟩

def Rows (B : Book) (T : ℝ) (k : ℕ) :=
  ∀ i, i < 6454 → ∀ p r : ℝ, region B i p r →
    ∃ (R : Row p r) (d : Fin R.m → ℝ),
      R.β = 0 ∧ 0 < R.L ∧ R.Uses (stage T k) d ∧ R.B < R.L*T + R.credit d

theorem cover {B : Book} {T : ℝ} {k : ℕ} (hc : Complete B) (h : Rows B T k) :
    Cover T k := by
  intro p r hp pr hh
  obtain ⟨i,hi,hit⟩ := hc p r hp pr hh
  exact h i hi p r hit

end Whitney.Successive.Atlas

