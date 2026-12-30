import WhitneyLean
import WhitneyWork.IntervalFlanks
import WhitneyWork.IntervalArcs
import WhitneyWork.IntervalChain
import WhitneyWork.IntervalAtlas

/-! The sharper threshold is unconditional on the two flanks.
The trisection argument gives a separate upper estimate on the whole interval. -/
namespace Whitney.Successive.Sums
open Whitney.Maximum Atlas

variable {g : ℝ → ℝ} {A p r : ℝ}

theorem short (H : Contacts.Profile g A p r) (h : p ≤ 1/1821) :
    A < threshold := by
  apply block0 H
  · norm_num [val,Atlas.num,den]
    exact H.left.le
  · simpa only [show val 281474976712476 = 1/1821 by norm_num [val,Atlas.num,den]] using h
  · rw [show val 0 = 0 by norm_num [val,Atlas.num,den]]
    linarith [H.middle,H.left]
  · rw [show val 281474976710656 = 1 by norm_num [val,Atlas.num,den]]
    linarith [H.right]

theorem wide (H : Contacts.Profile g A p r) (hr : 1/3 ≤ r) :
    A < threshold := by
  by_cases he : p ≤ 1/1821
  · exact short H he
  rcases le_total (1-r) (2*p) with h | h
  · exact (Refinement.close_pair H (by linarith) h).trans_lt (by norm_num [threshold])
  apply wholeWedge H hr
  · rw [show val lowRatio = 2 by norm_num [val,Atlas.num,den,lowRatio]]
    exact (le_div_iff₀ H.left).mpr h
  · rw [show val highRatio = 1272 by norm_num [val,Atlas.num,den,highRatio]]
    exact (div_le_iff₀ H.left).mpr (by linarith)

theorem side_bound (H : Contacts.Profile g A p r) (hp : p ≤ 1/3) (S : Side g A) :
    A < 644999823/1000000000 := by
  have ha : val 0 = 0 := by norm_num [val,Atlas.num,den]
  have hb : val third = 1/3 := by norm_num [val,Atlas.num,den,third]
  exact allArcs H S (by rw [ha]; exact H.left.le) (by rwa [hb])

theorem global_upper : W 3 ≤ ENNReal.ofReal (644999823/1000000000) := by
  apply Contacts.transfer (by norm_num)
  intro g A p r hp H
  rcases le_total (1/3) r with h | h
  · exact (wide H h).le.trans (by norm_num [threshold])
  rcases choice H with k | k
  · exact (side_bound H (hp.trans h) k).le
  · exact (side_bound H.reflect h k).le

theorem third_bounds :
    ENNReal.ofReal (64256/100000) < W 3 ∧ W 3 < ENNReal.ofReal (645/1000) :=
  ⟨Lower.lower_bound,global_upper.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))⟩

set_option maxHeartbeats 0 in
theorem remaining (H : Contacts.Profile g A p r) (hp : p ≤ r) (he : threshold ≤ A) :
    1/1821 < p ∧ r < 1/3 ∧
    ∃ i, 34 ≤ i ∧ i < 6454 ∧ inside book i p r := by
  have a : 1/1821 < p := lt_of_not_ge (fun h => (short H h).not_ge he)
  have b : r < 1/3 := lt_of_not_ge (fun h => (wide H h).not_ge he)
  have h : check book 34 6454 bottom edge third edge third = true := by decide +kernel
  have v₁ : val edge = 1/1821 := by norm_num [val,Atlas.num,den,edge]
  have v₂ : val third = 1/3 := by norm_num [val,Atlas.num,den,third]
  exact ⟨a,b,hits _ h hp (by linarith) (by linarith) (by linarith) (by linarith)⟩

end Whitney.Successive.Sums

