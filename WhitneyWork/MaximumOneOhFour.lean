import WhitneyLean
import WhitneyWork.MaximumFastProof
import WhitneyWork.MaximumStrips104
import WhitneyWork.MaximumTwoFifty
import WhitneyWork.MaximumPaid104
import WhitneyWork.MaximumPaid108
import WhitneyWork.MaximumPaid112
import WhitneyWork.MaximumPaid116
import WhitneyWork.MaximumPaid120
import WhitneyWork.MaximumPaid124
import WhitneyWork.MaximumPaid128
import WhitneyWork.MaximumPaid132
import WhitneyWork.MaximumPaid136
import WhitneyWork.MaximumPaid140
import WhitneyWork.MaximumPaid144
import WhitneyWork.MaximumPaid148
import WhitneyWork.MaximumPaid152
import WhitneyWork.MaximumPaid156
import WhitneyWork.MaximumPaid160
import WhitneyWork.MaximumPaid164
import WhitneyWork.MaximumPaid168
import WhitneyWork.MaximumPaid172
import WhitneyWork.MaximumPaid176
import WhitneyWork.MaximumPaid180
import WhitneyWork.MaximumPaid184
import WhitneyWork.MaximumPaid188
import WhitneyWork.MaximumPaid192
import WhitneyWork.MaximumPaid196
import WhitneyWork.MaximumPaid200
import WhitneyWork.MaximumPaid204
import WhitneyWork.MaximumPaid208
import WhitneyWork.MaximumPaid212
import WhitneyWork.MaximumPaid216
import WhitneyWork.MaximumPaid220
import WhitneyWork.MaximumPaid224
import WhitneyWork.MaximumPaid228
import WhitneyWork.MaximumPaid232
import WhitneyWork.MaximumPaid236
import WhitneyWork.MaximumPaid240
import WhitneyWork.MaximumPaid244
import WhitneyWork.MaximumPaid248

open scoped ENNReal Interval
open Set Polynomial MeasureTheory Whitney.Kryakin
noncomputable section
namespace Whitney.Maximum

variable {n : ℕ}

namespace Mid

set_option maxHeartbeats 3200000 in
theorem all_good (hn : 104 ≤ n) (hu : n ≤ 249) : Good n := by
  interval_cases n
  · exact Input.fast_certify (by decide) (by decide) paid104
  · exact Input.fast_certify (by decide) (by decide) paid105
  · exact Input.fast_certify (by decide) (by decide) paid106
  · exact Input.fast_certify (by decide) (by decide) paid107
  · exact Input.fast_certify (by decide) (by decide) paid108
  · exact Input.fast_certify (by decide) (by decide) paid109
  · exact Input.fast_certify (by decide) (by decide) paid110
  · exact Input.fast_certify (by decide) (by decide) paid111
  · exact Input.fast_certify (by decide) (by decide) paid112
  · exact Input.fast_certify (by decide) (by decide) paid113
  · exact Input.fast_certify (by decide) (by decide) paid114
  · exact Input.fast_certify (by decide) (by decide) paid115
  · exact Input.fast_certify (by decide) (by decide) paid116
  · exact Input.fast_certify (by decide) (by decide) paid117
  · exact Input.fast_certify (by decide) (by decide) paid118
  · exact Input.fast_certify (by decide) (by decide) paid119
  · exact Input.fast_certify (by decide) (by decide) paid120
  · exact Input.fast_certify (by decide) (by decide) paid121
  · exact Input.fast_certify (by decide) (by decide) paid122
  · exact Input.fast_certify (by decide) (by decide) paid123
  · exact Input.fast_certify (by decide) (by decide) paid124
  · exact Input.fast_certify (by decide) (by decide) paid125
  · exact Input.fast_certify (by decide) (by decide) paid126
  · exact Input.fast_certify (by decide) (by decide) paid127
  · exact Input.fast_certify (by decide) (by decide) paid128
  · exact Input.fast_certify (by decide) (by decide) paid129
  · exact Input.fast_certify (by decide) (by decide) paid130
  · exact Input.fast_certify (by decide) (by decide) paid131
  · exact Input.fast_certify (by decide) (by decide) paid132
  · exact Input.fast_certify (by decide) (by decide) paid133
  · exact Input.fast_certify (by decide) (by decide) paid134
  · exact Input.fast_certify (by decide) (by decide) paid135
  · exact Input.fast_certify (by decide) (by decide) paid136
  · exact Input.fast_certify (by decide) (by decide) paid137
  · exact Input.fast_certify (by decide) (by decide) paid138
  · exact Input.fast_certify (by decide) (by decide) paid139
  · exact Input.fast_certify (by decide) (by decide) paid140
  · exact Input.fast_certify (by decide) (by decide) paid141
  · exact Input.fast_certify (by decide) (by decide) paid142
  · exact Input.fast_certify (by decide) (by decide) paid143
  · exact Input.fast_certify (by decide) (by decide) paid144
  · exact Input.fast_certify (by decide) (by decide) paid145
  · exact Input.fast_certify (by decide) (by decide) paid146
  · exact Input.fast_certify (by decide) (by decide) paid147
  · exact Input.fast_certify (by decide) (by decide) paid148
  · exact Input.fast_certify (by decide) (by decide) paid149
  · exact Input.fast_certify (by decide) (by decide) paid150
  · exact Input.fast_certify (by decide) (by decide) paid151
  · exact Input.fast_certify (by decide) (by decide) paid152
  · exact Input.fast_certify (by decide) (by decide) paid153
  · exact Input.fast_certify (by decide) (by decide) paid154
  · exact Input.fast_certify (by decide) (by decide) paid155
  · exact Input.fast_certify (by decide) (by decide) paid156
  · exact Input.fast_certify (by decide) (by decide) paid157
  · exact Input.fast_certify (by decide) (by decide) paid158
  · exact Input.fast_certify (by decide) (by decide) paid159
  · exact Input.fast_certify (by decide) (by decide) paid160
  · exact Input.fast_certify (by decide) (by decide) paid161
  · exact Input.fast_certify (by decide) (by decide) paid162
  · exact Input.fast_certify (by decide) (by decide) paid163
  · exact Input.fast_certify (by decide) (by decide) paid164
  · exact Input.fast_certify (by decide) (by decide) paid165
  · exact Input.fast_certify (by decide) (by decide) paid166
  · exact Input.fast_certify (by decide) (by decide) paid167
  · exact Input.fast_certify (by decide) (by decide) paid168
  · exact Input.fast_certify (by decide) (by decide) paid169
  · exact Input.fast_certify (by decide) (by decide) paid170
  · exact Input.fast_certify (by decide) (by decide) paid171
  · exact Input.fast_certify (by decide) (by decide) paid172
  · exact Input.fast_certify (by decide) (by decide) paid173
  · exact Input.fast_certify (by decide) (by decide) paid174
  · exact Input.fast_certify (by decide) (by decide) paid175
  · exact Input.fast_certify (by decide) (by decide) paid176
  · exact Input.fast_certify (by decide) (by decide) paid177
  · exact Input.fast_certify (by decide) (by decide) paid178
  · exact Input.fast_certify (by decide) (by decide) paid179
  · exact Input.fast_certify (by decide) (by decide) paid180
  · exact Input.fast_certify (by decide) (by decide) paid181
  · exact Input.fast_certify (by decide) (by decide) paid182
  · exact Input.fast_certify (by decide) (by decide) paid183
  · exact Input.fast_certify (by decide) (by decide) paid184
  · exact Input.fast_certify (by decide) (by decide) paid185
  · exact Input.fast_certify (by decide) (by decide) paid186
  · exact Input.fast_certify (by decide) (by decide) paid187
  · exact Input.fast_certify (by decide) (by decide) paid188
  · exact Input.fast_certify (by decide) (by decide) paid189
  · exact Input.fast_certify (by decide) (by decide) paid190
  · exact Input.fast_certify (by decide) (by decide) paid191
  · exact Input.fast_certify (by decide) (by decide) paid192
  · exact Input.fast_certify (by decide) (by decide) paid193
  · exact Input.fast_certify (by decide) (by decide) paid194
  · exact Input.fast_certify (by decide) (by decide) paid195
  · exact Input.fast_certify (by decide) (by decide) paid196
  · exact Input.fast_certify (by decide) (by decide) paid197
  · exact Input.fast_certify (by decide) (by decide) paid198
  · exact Input.fast_certify (by decide) (by decide) paid199
  · exact Input.fast_certify (by decide) (by decide) paid200
  · exact Input.fast_certify (by decide) (by decide) paid201
  · exact Input.fast_certify (by decide) (by decide) paid202
  · exact Input.fast_certify (by decide) (by decide) paid203
  · exact Input.fast_certify (by decide) (by decide) paid204
  · exact Input.fast_certify (by decide) (by decide) paid205
  · exact Input.fast_certify (by decide) (by decide) paid206
  · exact Input.fast_certify (by decide) (by decide) paid207
  · exact Input.fast_certify (by decide) (by decide) paid208
  · exact Input.fast_certify (by decide) (by decide) paid209
  · exact Input.fast_certify (by decide) (by decide) paid210
  · exact Input.fast_certify (by decide) (by decide) paid211
  · exact Input.fast_certify (by decide) (by decide) paid212
  · exact Input.fast_certify (by decide) (by decide) paid213
  · exact Input.fast_certify (by decide) (by decide) paid214
  · exact Input.fast_certify (by decide) (by decide) paid215
  · exact Input.fast_certify (by decide) (by decide) paid216
  · exact Input.fast_certify (by decide) (by decide) paid217
  · exact Input.fast_certify (by decide) (by decide) paid218
  · exact Input.fast_certify (by decide) (by decide) paid219
  · exact Input.fast_certify (by decide) (by decide) paid220
  · exact Input.fast_certify (by decide) (by decide) paid221
  · exact Input.fast_certify (by decide) (by decide) paid222
  · exact Input.fast_certify (by decide) (by decide) paid223
  · exact Input.fast_certify (by decide) (by decide) paid224
  · exact Input.fast_certify (by decide) (by decide) paid225
  · exact Input.fast_certify (by decide) (by decide) paid226
  · exact Input.fast_certify (by decide) (by decide) paid227
  · exact Input.fast_certify (by decide) (by decide) paid228
  · exact Input.fast_certify (by decide) (by decide) paid229
  · exact Input.fast_certify (by decide) (by decide) paid230
  · exact Input.fast_certify (by decide) (by decide) paid231
  · exact Input.fast_certify (by decide) (by decide) paid232
  · exact Input.fast_certify (by decide) (by decide) paid233
  · exact Input.fast_certify (by decide) (by decide) paid234
  · exact Input.fast_certify (by decide) (by decide) paid235
  · exact Input.fast_certify (by decide) (by decide) paid236
  · exact Input.fast_certify (by decide) (by decide) paid237
  · exact Input.fast_certify (by decide) (by decide) paid238
  · exact Input.fast_certify (by decide) (by decide) paid239
  · exact Input.fast_certify (by decide) (by decide) paid240
  · exact Input.fast_certify (by decide) (by decide) paid241
  · exact Input.fast_certify (by decide) (by decide) paid242
  · exact Input.fast_certify (by decide) (by decide) paid243
  · exact Input.fast_certify (by decide) (by decide) paid244
  · exact Input.fast_certify (by decide) (by decide) paid245
  · exact Input.fast_certify (by decide) (by decide) paid246
  · exact Input.fast_certify (by decide) (by decide) paid247
  · exact Input.fast_certify (by decide) (by decide) paid248
  · exact Input.fast_certify (by decide) (by decide) paid249

end Mid

theorem firstCell_104 (hn : 104 ≤ n) : FirstCell n := by
  rcases le_or_gt 250 n with h|h
  · exact firstCell_250 h
  have G := Mid.all_good hn (by omega)
  intro f H hu x hx y hy
  rw [radius,ite_eq_right (by omega : ¬ n < 25)]
  apply (le_abs_self _).trans
  have ht := Mid.strip_zero G f H hu
  have h0 : 0 ≤ harmonicSum n := by linarith [G.lo]
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm]
    have hb := ht x y hx h hy.2 (by exact mul_nonneg h0 (sub_nonneg.mpr h.le))
    linarith only [hb]
  · rw [h];norm_num
  · have hb := ht y x hy h hx.2 (by exact mul_nonneg h0 (sub_nonneg.mpr h.le))
    linarith only [hb]


theorem upper_104 (hn : 104 ≤ n) : W n ≤ ENNReal.ofReal (642124/1000000) :=
  upper_of_firstCell (by omega) (firstCell_104 hn)

theorem from_104 (hn : 104 ≤ n) : W n < W 3 := compare (upper_104 hn)

theorem outside_9_103 (hn : 0 < n) (hr : n ≤ 8 ∨ 104 ≤ n) :
    W n ≤ W 3 ∧ (n ≠ 3 → W n < W 3) := by
  rcases hr with h|h
  · exact ⟨through_eight hn h,through_eight_strict hn h⟩
  · exact ⟨(from_104 h).le,fun _ => from_104 h⟩

theorem maximum_of_cell_9_103
    (hm : ∀ k : ℕ, 9 ≤ k → k ≤ 103 → FirstCell k) (hn : 0 < n) :
    W n ≤ W 3 ∧ (n ≠ 3 → W n < W 3) := by
  apply max_of_firstCell _ hn
  intro k hk
  rcases le_or_gt k 103 with h|h
  · exact hm k hk h
  · exact firstCell_104 h

end Whitney.Maximum
