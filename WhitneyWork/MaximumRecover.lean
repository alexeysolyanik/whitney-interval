import WhitneyLean
import WhitneyWork.MaximumPeaks

/-! Reconstruction of an arithmetic progression from two of its entries. -/
open scoped ENNReal
open Set Polynomial Filter
noncomputable section
namespace Whitney.Maximum

variable {z : ℤ → ℝ} {B r x y u v : ℝ} {S : Finset ℤ}
theorem Sample.recover (H : Sample z B) (hz : ∀ k, k ∉ S → z k = 0)
    (hr : 0 < r) (hs : r ≤ 1/8)
    (hx : ¬ Bad r x) (hy : ¬ Bad r y) (hu : ¬ Bad r u) (hv : ¬ Bad r v)
    (hl : 0 ≤ x) (ho : x ≤ v)
    (a h : ℤ) (ha : |x-a| ≤ r) (hb : |y-↑(a+h)| ≤ r)
    (hc : |u-↑(a+2*h)| ≤ r) (hd : |v-↑(a+3*h)| ≤ r) :
    |spikes z S r x - 3*spikes z S r y + 3*spikes z S r u - spikes z S r v| ≤ B := by
  rw [spikes_good hz hr hs hx ha,spikes_good hz hr hs hy hb,spikes_good hz hr hs hu hc,
    spikes_good hz hr hs hv hd]
  apply H.step
  · have hh : (-1:ℝ) < a := by linarith [(abs_le.mp ha).2]
    have : (-1:ℤ) < a := by exact_mod_cast hh
    omega
  · push_cast at hd
    have hh : (-1:ℝ) < h := by linarith [(abs_le.mp ha).1,(abs_le.mp hd).2]
    have : (-1:ℤ) < h := by exact_mod_cast hh
    omega

set_option maxHeartbeats 1500000 in
theorem Sample.good_bound (H : Sample z B) (hz : ∀ k, k ∉ S → z k = 0)
    (hr : 0 < r) (hs : r ≤ 1/8)
    (hx : ¬ Bad r x) (hy : ¬ Bad r y) (hu : ¬ Bad r u) (hv : ¬ Bad r v)
    (hl : 0 ≤ x) (ho : x ≤ v) (e : x+u=2*y) (e' : y+v=2*u) :
    |spikes z S r x - 3*spikes z S r y + 3*spikes z S r u - spikes z S r v| ≤ B := by
  have recov := H.recover hz hr hs hx hy hu hv hl ho
  by_cases sx : spikes z S r x = 0
  swap
  · obtain ⟨k,hk⟩ := H.hit hz hr hs hx sx
    obtain ⟨h₁,h₂⟩ := abs_le.mp hk
    by_cases sy : spikes z S r y = 0
    swap
    · obtain ⟨l,hj⟩ := H.hit hz hr hs hy sy
      obtain ⟨h₃,h₄⟩ := abs_le.mp hj
      apply recov (6*k-0*l) (6*(l-k)) <;>
        push_cast <;> apply abs_le.mpr <;> constructor <;> linarith only [e,e',hr,h₁,h₂,h₃,h₄]
    by_cases su : spikes z S r u = 0
    swap
    · obtain ⟨l,hj⟩ := H.hit hz hr hs hu su
      obtain ⟨h₃,h₄⟩ := abs_le.mp hj
      apply recov (6*k-0*l) (3*(l-k)) <;>
        push_cast <;> apply abs_le.mpr <;> constructor <;> linarith only [e,e',hr,h₁,h₂,h₃,h₄]
    by_cases sv : spikes z S r v = 0
    swap
    · obtain ⟨l,hj⟩ := H.hit hz hr hs hv sv
      obtain ⟨h₃,h₄⟩ := abs_le.mp hj
      apply recov (6*k-0*l) (2*(l-k)) <;>
        push_cast <;> apply abs_le.mpr <;> constructor <;> linarith only [e,e',hr,h₁,h₂,h₃,h₄]
    simp only [sy,su,sv,mul_zero,add_zero,sub_zero]
    exact H.spikes_bound hz hr hs _
  by_cases sy : spikes z S r y = 0
  swap
  · obtain ⟨k,hk⟩ := H.hit hz hr hs hy sy
    obtain ⟨h₁,h₂⟩ := abs_le.mp hk
    by_cases su : spikes z S r u = 0
    swap
    · obtain ⟨l,hj⟩ := H.hit hz hr hs hu su
      obtain ⟨h₃,h₄⟩ := abs_le.mp hj
      apply recov (12*k-6*l) (6*(l-k)) <;>
        push_cast <;> apply abs_le.mpr <;> constructor <;> linarith only [e,e',hr,h₁,h₂,h₃,h₄]
    by_cases sv : spikes z S r v = 0
    swap
    · obtain ⟨l,hj⟩ := H.hit hz hr hs hv sv
      obtain ⟨h₃,h₄⟩ := abs_le.mp hj
      apply recov (9*k-3*l) (3*(l-k)) <;>
        push_cast <;> apply abs_le.mpr <;> constructor <;> linarith only [e,e',hr,h₁,h₂,h₃,h₄]
    simp only [sx,su,sv,mul_zero,add_zero,sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact H.middle hz hr hs hy hl (by linarith) sx
  by_cases su : spikes z S r u = 0
  swap
  · obtain ⟨k,hk⟩ := H.hit hz hr hs hu su
    obtain ⟨h₁,h₂⟩ := abs_le.mp hk
    by_cases sv : spikes z S r v = 0
    swap
    · obtain ⟨l,hj⟩ := H.hit hz hr hs hv sv
      obtain ⟨h₃,h₄⟩ := abs_le.mp hj
      apply recov (18*k-12*l) (6*(l-k)) <;>
        push_cast <;> apply abs_le.mpr <;> constructor <;> linarith only [e,e',hr,h₁,h₂,h₃,h₄]
    simp only [sx,sy,sv,mul_zero,zero_add,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact H.middle hz hr hs hu hl (by linarith) sx
  simp only [sx,sy,su,mul_zero,sub_zero,zero_add,zero_sub,abs_neg]
  exact H.spikes_bound hz hr hs _

end Whitney.Maximum
