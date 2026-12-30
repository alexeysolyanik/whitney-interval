import WhitneyLean
import WhitneyWork.MaximumMargins
import WhitneyWork.MaximumCover4
import WhitneyWork.MaximumAlternate
import WhitneyWork.MaximumLower

/-! The finite-order part of Theorem 4 of V7. -/
open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

variable {n : ℕ} {f : ℝ → ℝ} {T p q r s t : ℝ}

theorem obstruction (hn : 5 ≤ n) (hu : n ≤ 8) (H : Signal n f T)
    (h₀ : f 0 = 1) (h₁ : f 1 = -1) (h₂ : f q = 1) (h₃ : f r = -1)
    (hq : 1 < q) (hr : q < r) (ht : q ≤ T-r)
    (he : n ≠ 5 → beta n * r ≤ 2*T) : False := by
  have data : Quad n f T q r :=
    ⟨hu,H,hq,wide hn hu H h₂ h₃ hr ht,not_short hn hu H h₀ h₁,fun _ => by linarith,
      he,h₀,h₁,h₂,h₃⟩
  have hc : Tail n 1 := by
    interval_cases n
    · exact edge5_1
    · exact edge6_1
    · exact edge7_1
    · exact edge8_1
  exact hc data (by simpa using hq.le)

theorem normalized4 (H : Signal 4 f T) (h₀ : f 0 = 1) (h₁ : f 1 = -1)
    (h₂ : f q = 1) (hq : 1 < q) (ht : q+q ≤ T) : False :=
  fourth_all cover_four H h₀ h₁ h₂ hq (by linarith)

theorem normalized5 (H : Signal 5 f T) (h₀ : f 0 = 1) (h₁ : f 1 = -1)
    (h₂ : f q = 1) (h₃ : f r = -1) (hq : 1 < q) (hr : q < r)
    (ht : q+r ≤ T) : False :=
  obstruction (by decide) (by decide) H h₀ h₁ h₂ h₃ hq hr (by linarith) (by simp)

theorem normalized6 (H : Signal 6 f T) (h₀ : f 0 = 1) (h₁ : f 1 = -1)
    (h₂ : f q = 1) (h₃ : f r = -1) (hq : 1 < q) (hr : q < r)
    (ht : r+r ≤ T) : False :=
  obstruction (by decide) (by decide) H h₀ h₁ h₂ h₃ hq hr (by linarith)
    (by norm_num [beta];linarith)

theorem normalized7 (H : Signal 7 f T) (h₀ : f 0 = 1) (h₁ : f 1 = -1)
    (h₂ : f q = 1) (h₃ : f r = -1) (h₄ : f s = 1)
    (hq : 1 < q) (hr : q < r) (hs : r < s) (ht : r+s ≤ T) : False := by
  have h := H.change (c := -1) (by norm_num) 1 0 T (by intro x hx;simpa)
  have e := wide (n := 7) (by decide) (by decide) h (p := r) (q := s)
    (by simp [h₃]) (by simp [h₄]) hs (by linarith)
  apply obstruction (by decide) (by decide) H h₀ h₁ h₂ h₃ hq hr (by linarith)
  norm_num [beta,alpha] at e ⊢
  linarith

theorem normalized8 (H : Signal 8 f T) (h₀ : f 0 = 1) (h₁ : f 1 = -1)
    (h₂ : f q = 1) (h₃ : f r = -1) (h₄ : f s = 1) (h₅ : f t = -1)
    (hq : 1 < q) (hr : q < r) (hs : r < s) (hu : s < t) (ht : r+t ≤ T) : False := by
  have e := triple8 H h₃ h₄ h₅ hs hu (by linarith)
  apply obstruction (by decide) (by decide) H h₀ h₁ h₂ h₃ hq hr (by linarith)
  norm_num [beta]
  linarith

theorem ordered4 (H : Signal 4 f 1) {x0 x1 x2 : ℝ}
    (h₀ : 0 ≤ x0) (hT : T ≤ 1)
    (e0 : f x0 = 1) (e1 : f x1 = -1) (e2 : f x2 = 1)
    (h1 : x0 < x1) (h2 : x1 < x2)
    (ht : x2+x2 ≤ T+x0) : False := by
  have hp := sub_pos.mpr h1
  apply normalized4 (H.localize h₀ h1 hT) (localize_first _ _ _ |>.trans e0)
    (localize_next _ _ _ |>.trans e1)
    ((localize_rel h1 _ _).trans e2)
  · exact (one_lt_div hp).mpr (by linarith)
  · unfold rel
    rw [← add_div,div_le_div_iff_of_pos_right hp]
    linarith

theorem excludes4 : Excludes 4 := by
  intro f H h
  obtain ⟨x0,e0,_,x1,e1,l1,x2,e2,l2,x3,e3,l3,x4,e4,l4,_⟩ := h
  have h1 := contact_strict l1 e0.2 e1.2 (by norm_num)
  have h2 := contact_strict l2 e1.2 e2.2 (by norm_num)
  have h3 := contact_strict l3 e2.2 e3.2 (by norm_num)
  have h4 := contact_strict l4 e3.2 e4.2 (by norm_num)
  rcases le_total (x2+x2) (x4+x0) with h|h
  · exact ordered4 H e0.1.1 e4.1.2 e0.2 e1.2 e2.2
      h1 h2 h
  · apply ordered4 (H.reverse (c := 1) (by norm_num))
      (x0 := 1-x4) (x1 := 1-x3) (x2 := 1-x2) (T := 1-x0)
    · linarith [e4.1.2]
    · linarith [e0.1.1]
    · simp [e4.2]
    · simp [e3.2]
    · simp [e2.2]
    all_goals linarith

theorem ordered5 (H : Signal 5 f 1) {x0 x1 x2 x3 : ℝ}
    (h₀ : 0 ≤ x0) (hT : T ≤ 1)
    (e0 : f x0 = 1) (e1 : f x1 = -1) (e2 : f x2 = 1) (e3 : f x3 = -1)
    (h1 : x0 < x1) (h2 : x1 < x2) (h3 : x2 < x3)
    (ht : x2+x3 ≤ T+x0) : False := by
  have hp := sub_pos.mpr h1
  apply normalized5 (H.localize h₀ h1 hT) (localize_first _ _ _ |>.trans e0)
    (localize_next _ _ _ |>.trans e1)
    ((localize_rel h1 _ _).trans e2)
    ((localize_rel h1 _ _).trans e3)
  · exact (one_lt_div hp).mpr (by linarith)
  · exact div_lt_div_of_pos_right (by linarith) hp
  · unfold rel
    rw [← add_div,div_le_div_iff_of_pos_right hp]
    linarith

theorem excludes5 : Excludes 5 := by
  intro f H h
  obtain ⟨x0,e0,_,x1,e1,l1,x2,e2,l2,x3,e3,l3,x4,e4,l4,x5,e5,l5,_⟩ := h
  have h1 := contact_strict l1 e0.2 e1.2 (by norm_num)
  have h2 := contact_strict l2 e1.2 e2.2 (by norm_num)
  have h3 := contact_strict l3 e2.2 e3.2 (by norm_num)
  have h4 := contact_strict l4 e3.2 e4.2 (by norm_num)
  have h5 := contact_strict l5 e4.2 e5.2 (by norm_num)
  rcases le_total (x2+x3) (x5+x0) with h|h
  · exact ordered5 H e0.1.1 e5.1.2 e0.2 e1.2 e2.2 e3.2
      h1 h2 h3 h
  · apply ordered5 (H.reverse (c := -1) (by norm_num))
      (x0 := 1-x5) (x1 := 1-x4) (x2 := 1-x3) (x3 := 1-x2) (T := 1-x0)
    · linarith [e5.1.2]
    · linarith [e0.1.1]
    · simp [e5.2]
    · simp [e4.2]
    · simp [e3.2]
    · simp [e2.2]
    all_goals linarith

theorem ordered6 (H : Signal 6 f 1) {x0 x1 x2 x3 : ℝ}
    (h₀ : 0 ≤ x0) (hT : T ≤ 1)
    (e0 : f x0 = 1) (e1 : f x1 = -1) (e2 : f x2 = 1) (e3 : f x3 = -1)
    (h1 : x0 < x1) (h2 : x1 < x2) (h3 : x2 < x3)
    (ht : x3+x3 ≤ T+x0) : False := by
  have hp := sub_pos.mpr h1
  apply normalized6 (H.localize h₀ h1 hT) (localize_first _ _ _ |>.trans e0)
    (localize_next _ _ _ |>.trans e1)
    ((localize_rel h1 _ _).trans e2)
    ((localize_rel h1 _ _).trans e3)
  · exact (one_lt_div hp).mpr (by linarith)
  · exact div_lt_div_of_pos_right (by linarith) hp
  · unfold rel
    rw [← add_div,div_le_div_iff_of_pos_right hp]
    linarith

theorem excludes6 : Excludes 6 := by
  intro f H h
  obtain ⟨x0,e0,_,x1,e1,l1,x2,e2,l2,x3,e3,l3,x4,e4,l4,x5,e5,l5,x6,e6,l6,_⟩ := h
  have h1 := contact_strict l1 e0.2 e1.2 (by norm_num)
  have h2 := contact_strict l2 e1.2 e2.2 (by norm_num)
  have h3 := contact_strict l3 e2.2 e3.2 (by norm_num)
  have h4 := contact_strict l4 e3.2 e4.2 (by norm_num)
  have h5 := contact_strict l5 e4.2 e5.2 (by norm_num)
  have h6 := contact_strict l6 e5.2 e6.2 (by norm_num)
  rcases le_total (x3+x3) (x6+x0) with h|h
  · exact ordered6 H e0.1.1 e6.1.2 e0.2 e1.2 e2.2 e3.2
      h1 h2 h3 h
  · apply ordered6 (H.reverse (c := 1) (by norm_num))
      (x0 := 1-x6) (x1 := 1-x5) (x2 := 1-x4) (x3 := 1-x3) (T := 1-x0)
    · linarith [e6.1.2]
    · linarith [e0.1.1]
    · simp [e6.2]
    · simp [e5.2]
    · simp [e4.2]
    · simp [e3.2]
    all_goals linarith

theorem ordered7 (H : Signal 7 f 1) {x0 x1 x2 x3 x4 : ℝ}
    (h₀ : 0 ≤ x0) (hT : T ≤ 1)
    (e0 : f x0 = 1) (e1 : f x1 = -1) (e2 : f x2 = 1) (e3 : f x3 = -1) (e4 : f x4 = 1)
    (h1 : x0 < x1) (h2 : x1 < x2) (h3 : x2 < x3) (h4 : x3 < x4)
    (ht : x3+x4 ≤ T+x0) : False := by
  have hp := sub_pos.mpr h1
  apply normalized7 (H.localize h₀ h1 hT) (localize_first _ _ _ |>.trans e0)
    (localize_next _ _ _ |>.trans e1)
    ((localize_rel h1 _ _).trans e2)
    ((localize_rel h1 _ _).trans e3)
    ((localize_rel h1 _ _).trans e4)
  · exact (one_lt_div hp).mpr (by linarith)
  · exact div_lt_div_of_pos_right (by linarith) hp
  · exact div_lt_div_of_pos_right (by linarith) hp
  · unfold rel
    rw [← add_div,div_le_div_iff_of_pos_right hp]
    linarith

theorem excludes7 : Excludes 7 := by
  intro f H h
  obtain ⟨x0,e0,_,x1,e1,l1,x2,e2,l2,x3,e3,l3,x4,e4,l4,x5,e5,l5,x6,e6,l6,x7,e7,l7,_⟩ := h
  have h1 := contact_strict l1 e0.2 e1.2 (by norm_num)
  have h2 := contact_strict l2 e1.2 e2.2 (by norm_num)
  have h3 := contact_strict l3 e2.2 e3.2 (by norm_num)
  have h4 := contact_strict l4 e3.2 e4.2 (by norm_num)
  have h5 := contact_strict l5 e4.2 e5.2 (by norm_num)
  have h6 := contact_strict l6 e5.2 e6.2 (by norm_num)
  have h7 := contact_strict l7 e6.2 e7.2 (by norm_num)
  rcases le_total (x3+x4) (x7+x0) with h|h
  · exact ordered7 H e0.1.1 e7.1.2 e0.2 e1.2 e2.2 e3.2 e4.2
      h1 h2 h3 h4 h
  · apply ordered7 (H.reverse (c := -1) (by norm_num))
      (x0 := 1-x7) (x1 := 1-x6) (x2 := 1-x5) (x3 := 1-x4) (x4 := 1-x3) (T := 1-x0)
    · linarith [e7.1.2]
    · linarith [e0.1.1]
    · simp [e7.2]
    · simp [e6.2]
    · simp [e5.2]
    · simp [e4.2]
    · simp [e3.2]
    all_goals linarith

theorem ordered8 (H : Signal 8 f 1) {x0 x1 x2 x3 x4 x5 : ℝ}
    (h₀ : 0 ≤ x0) (hT : T ≤ 1)
    (e0 : f x0 = 1) (e1 : f x1 = -1) (e2 : f x2 = 1) (e3 : f x3 = -1) (e4 : f x4 = 1) (e5 : f x5 = -1)
    (h1 : x0 < x1) (h2 : x1 < x2) (h3 : x2 < x3) (h4 : x3 < x4) (h5 : x4 < x5)
    (ht : x3+x5 ≤ T+x0) : False := by
  have hp := sub_pos.mpr h1
  apply normalized8 (H.localize h₀ h1 hT) (localize_first _ _ _ |>.trans e0)
    (localize_next _ _ _ |>.trans e1)
    ((localize_rel h1 _ _).trans e2)
    ((localize_rel h1 _ _).trans e3)
    ((localize_rel h1 _ _).trans e4)
    ((localize_rel h1 _ _).trans e5)
  · exact (one_lt_div hp).mpr (by linarith)
  · exact div_lt_div_of_pos_right (by linarith) hp
  · exact div_lt_div_of_pos_right (by linarith) hp
  · exact div_lt_div_of_pos_right (by linarith) hp
  · unfold rel
    rw [← add_div,div_le_div_iff_of_pos_right hp]
    linarith

theorem excludes8 : Excludes 8 := by
  intro f H h
  obtain ⟨x0,e0,_,x1,e1,l1,x2,e2,l2,x3,e3,l3,x4,e4,l4,x5,e5,l5,x6,e6,l6,x7,e7,l7,x8,e8,l8,_⟩ := h
  have h1 := contact_strict l1 e0.2 e1.2 (by norm_num)
  have h2 := contact_strict l2 e1.2 e2.2 (by norm_num)
  have h3 := contact_strict l3 e2.2 e3.2 (by norm_num)
  have h4 := contact_strict l4 e3.2 e4.2 (by norm_num)
  have h5 := contact_strict l5 e4.2 e5.2 (by norm_num)
  have h6 := contact_strict l6 e5.2 e6.2 (by norm_num)
  have h7 := contact_strict l7 e6.2 e7.2 (by norm_num)
  have h8 := contact_strict l8 e7.2 e8.2 (by norm_num)
  rcases le_total (x3+x5) (x8+x0) with h|h
  · exact ordered8 H e0.1.1 e8.1.2 e0.2 e1.2 e2.2 e3.2 e4.2 e5.2
      h1 h2 h3 h4 h5 h
  · apply ordered8 (H.reverse (c := 1) (by norm_num))
      (x0 := 1-x8) (x1 := 1-x7) (x2 := 1-x6) (x3 := 1-x5) (x4 := 1-x4) (x5 := 1-x3) (T := 1-x0)
    · linarith [e8.1.2]
    · linarith [e0.1.1]
    · simp [e8.2]
    · simp [e7.2]
    · simp [e6.2]
    · simp [e5.2]
    · simp [e4.2]
    · simp [e3.2]
    all_goals linarith

theorem small_upper (hl : 4 ≤ n) (hu : n ≤ 8) : W n ≤ ENNReal.ofReal (500/779) := by
  apply upper_of_excludes (by omega)
  interval_cases n
  · exact excludes4
  · exact excludes5
  · exact excludes6
  · exact excludes7
  · exact excludes8

theorem small_strict (hl : 4 ≤ n) (hu : n ≤ 8) : W n < W 3 :=
  compare ((small_upper hl hu).trans (ENNReal.ofReal_le_ofReal (by norm_num)))

theorem through_eight_strict (hn : 0 < n) (hu : n ≤ 8) (he : n ≠ 3) : W n < W 3 := by
  rcases lt_or_ge n 4 with h|h
  · rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
    · exact first_lt
    · exact second_lt
  · exact small_strict h hu

theorem through_eight (hn : 0 < n) (hu : n ≤ 8) : W n ≤ W 3 := by
  by_cases he : n = 3
  · exact he ▸ le_rfl
  · exact (through_eight_strict hn hu he).le

end Whitney.Maximum
