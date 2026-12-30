import WhitneyLean
import WhitneyWork.MaximumCover
import WhitneyWork.MaximumN8B0
import WhitneyWork.MaximumN8B1
import WhitneyWork.MaximumN8B2
import WhitneyWork.MaximumN8B3
import WhitneyWork.MaximumN8B4
import WhitneyWork.MaximumN8B5
import WhitneyWork.MaximumN8B6
import WhitneyWork.MaximumN8B7

namespace Whitney.Maximum
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.style.longLine false
theorem edge8_22 : Tail 8 22 := end_strip (by decide)

theorem band8_21 : Above 8 1 21 29 :=
  @step_up 8 1 21 29 (@triangle 8 1 21 29 1 (by decide) (by decide) m8_212) (@triangle 8 1 21 29 2 (by decide) (by decide) m8_213) <|
  (@high_out 8 1 21 30 (by decide) (by decide))
theorem edge8_21 : Tail 8 21 := strip (by decide) band8_21 edge8_22

theorem band8_20 : Above 8 1 20 27 :=
  @step_up 8 1 20 27 (@triangle 8 1 20 27 1 (by decide) (by decide) m8_206) (@triangle 8 1 20 27 2 (by decide) (by decide) m8_207) <|
  @step_up 8 1 20 28 (@triangle 8 1 20 28 1 (by decide) (by decide) m8_208) (@triangle 8 1 20 28 2 (by decide) (by decide) m8_209) <|
  @step_up 8 1 20 29 (@triangle 8 1 20 29 1 (by decide) (by decide) m8_210) (@triangle 8 1 20 29 2 (by decide) (by decide) m8_211) <|
  (@high_out 8 1 20 30 (by decide) (by decide))
theorem edge8_20 : Tail 8 20 := strip (by decide) band8_20 edge8_21

theorem band8_19 : Above 8 1 19 26 :=
  @step_up 8 1 19 26 (@triangle 8 1 19 26 1 (by decide) (by decide) m8_198) (@triangle 8 1 19 26 2 (by decide) (by decide) m8_199) <|
  @step_up 8 1 19 27 (@triangle 8 1 19 27 1 (by decide) (by decide) m8_200) (@triangle 8 1 19 27 2 (by decide) (by decide) m8_201) <|
  @step_up 8 1 19 28 (@triangle 8 1 19 28 1 (by decide) (by decide) m8_202) (@triangle 8 1 19 28 2 (by decide) (by decide) m8_203) <|
  @step_up 8 1 19 29 (@triangle 8 1 19 29 1 (by decide) (by decide) m8_204) (@triangle 8 1 19 29 2 (by decide) (by decide) m8_205) <|
  (@high_out 8 1 19 30 (by decide) (by decide))
theorem edge8_19 : Tail 8 19 := strip (by decide) band8_19 edge8_20

theorem band8_18 : Above 8 1 18 25 :=
  @step_up 8 1 18 25 (@triangle 8 1 18 25 1 (by decide) (by decide) m8_188) (@triangle 8 1 18 25 2 (by decide) (by decide) m8_189) <|
  @step_up 8 1 18 26 (@triangle 8 1 18 26 1 (by decide) (by decide) m8_190) (@triangle 8 1 18 26 2 (by decide) (by decide) m8_191) <|
  @step_up 8 1 18 27 (@triangle 8 1 18 27 1 (by decide) (by decide) m8_192) (@triangle 8 1 18 27 2 (by decide) (by decide) m8_193) <|
  @step_up 8 1 18 28 (@triangle 8 1 18 28 1 (by decide) (by decide) m8_194) (@triangle 8 1 18 28 2 (by decide) (by decide) m8_195) <|
  @step_up 8 1 18 29 (@triangle 8 1 18 29 1 (by decide) (by decide) m8_196) (@triangle 8 1 18 29 2 (by decide) (by decide) m8_197) <|
  (@high_out 8 1 18 30 (by decide) (by decide))
theorem edge8_18 : Tail 8 18 := strip (by decide) band8_18 edge8_19

theorem band8_17 : Above 8 1 17 23 :=
  @step_up 8 1 17 23 (@triangle 8 1 17 23 1 (by decide) (by decide) m8_174) (@triangle 8 1 17 23 2 (by decide) (by decide) m8_175) <|
  @step_up 8 1 17 24 (@triangle 8 1 17 24 1 (by decide) (by decide) m8_176) (@triangle 8 1 17 24 2 (by decide) (by decide) m8_177) <|
  @step_up 8 1 17 25 (@triangle 8 1 17 25 1 (by decide) (by decide) m8_178) (@triangle 8 1 17 25 2 (by decide) (by decide) m8_179) <|
  @step_up 8 1 17 26 (@triangle 8 1 17 26 1 (by decide) (by decide) m8_180) (@triangle 8 1 17 26 2 (by decide) (by decide) m8_181) <|
  @step_up 8 1 17 27 (@triangle 8 1 17 27 1 (by decide) (by decide) m8_182) (@triangle 8 1 17 27 2 (by decide) (by decide) m8_183) <|
  @step_up 8 1 17 28 (@triangle 8 1 17 28 1 (by decide) (by decide) m8_184) (@triangle 8 1 17 28 2 (by decide) (by decide) m8_185) <|
  @step_up 8 1 17 29 (@triangle 8 1 17 29 1 (by decide) (by decide) m8_186) (@triangle 8 1 17 29 2 (by decide) (by decide) m8_187) <|
  (@high_out 8 1 17 30 (by decide) (by decide))
theorem edge8_17 : Tail 8 17 := strip (by decide) band8_17 edge8_18

theorem band8_16 : Above 8 1 16 22 :=
  @step_up 8 1 16 22 (@triangle 8 1 16 22 1 (by decide) (by decide) m8_158) (@triangle 8 1 16 22 2 (by decide) (by decide) m8_159) <|
  @step_up 8 1 16 23 (@triangle 8 1 16 23 1 (by decide) (by decide) m8_160) (@triangle 8 1 16 23 2 (by decide) (by decide) m8_161) <|
  @step_up 8 1 16 24 (@triangle 8 1 16 24 1 (by decide) (by decide) m8_162) (@triangle 8 1 16 24 2 (by decide) (by decide) m8_163) <|
  @step_up 8 1 16 25 (@triangle 8 1 16 25 1 (by decide) (by decide) m8_164) (@triangle 8 1 16 25 2 (by decide) (by decide) m8_165) <|
  @step_up 8 1 16 26 (@triangle 8 1 16 26 1 (by decide) (by decide) m8_166) (@triangle 8 1 16 26 2 (by decide) (by decide) m8_167) <|
  @step_up 8 1 16 27 (@triangle 8 1 16 27 1 (by decide) (by decide) m8_168) (@triangle 8 1 16 27 2 (by decide) (by decide) m8_169) <|
  @step_up 8 1 16 28 (@triangle 8 1 16 28 1 (by decide) (by decide) m8_170) (@triangle 8 1 16 28 2 (by decide) (by decide) m8_171) <|
  @step_up 8 1 16 29 (@triangle 8 1 16 29 1 (by decide) (by decide) m8_172) (@triangle 8 1 16 29 2 (by decide) (by decide) m8_173) <|
  (@high_out 8 1 16 30 (by decide) (by decide))
theorem edge8_16 : Tail 8 16 := strip (by decide) band8_16 edge8_17

theorem band8_15 : Above 8 1 15 20 :=
  @step_up 8 1 15 20 (@triangle 8 1 15 20 1 (by decide) (by decide) m8_138) (@triangle 8 1 15 20 2 (by decide) (by decide) m8_139) <|
  @step_up 8 1 15 21 (@triangle 8 1 15 21 1 (by decide) (by decide) m8_140) (@triangle 8 1 15 21 2 (by decide) (by decide) m8_141) <|
  @step_up 8 1 15 22 (@triangle 8 1 15 22 1 (by decide) (by decide) m8_142) (@triangle 8 1 15 22 2 (by decide) (by decide) m8_143) <|
  @step_up 8 1 15 23 (@triangle 8 1 15 23 1 (by decide) (by decide) m8_144) (@triangle 8 1 15 23 2 (by decide) (by decide) m8_145) <|
  @step_up 8 1 15 24 (@triangle 8 1 15 24 1 (by decide) (by decide) m8_146) (@triangle 8 1 15 24 2 (by decide) (by decide) m8_147) <|
  @step_up 8 1 15 25 (@triangle 8 1 15 25 1 (by decide) (by decide) m8_148) (@triangle 8 1 15 25 2 (by decide) (by decide) m8_149) <|
  @step_up 8 1 15 26 (@triangle 8 1 15 26 1 (by decide) (by decide) m8_150) (@triangle 8 1 15 26 2 (by decide) (by decide) m8_151) <|
  @step_up 8 1 15 27 (@triangle 8 1 15 27 1 (by decide) (by decide) m8_152) (@triangle 8 1 15 27 2 (by decide) (by decide) m8_153) <|
  @step_up 8 1 15 28 (@triangle 8 1 15 28 1 (by decide) (by decide) m8_154) (@triangle 8 1 15 28 2 (by decide) (by decide) m8_155) <|
  @step_up 8 1 15 29 (@triangle 8 1 15 29 1 (by decide) (by decide) m8_156) (@triangle 8 1 15 29 2 (by decide) (by decide) m8_157) <|
  (@high_out 8 1 15 30 (by decide) (by decide))
theorem edge8_15 : Tail 8 15 := strip (by decide) band8_15 edge8_16

theorem band8_14 : Above 8 1 14 19 :=
  @step_up 8 1 14 19 (@triangle 8 1 14 19 1 (by decide) (by decide) m8_116) (@triangle 8 1 14 19 2 (by decide) (by decide) m8_117) <|
  @step_up 8 1 14 20 (@triangle 8 1 14 20 1 (by decide) (by decide) m8_118) (@triangle 8 1 14 20 2 (by decide) (by decide) m8_119) <|
  @step_up 8 1 14 21 (@triangle 8 1 14 21 1 (by decide) (by decide) m8_120) (@triangle 8 1 14 21 2 (by decide) (by decide) m8_121) <|
  @step_up 8 1 14 22 (@triangle 8 1 14 22 1 (by decide) (by decide) m8_122) (@triangle 8 1 14 22 2 (by decide) (by decide) m8_123) <|
  @step_up 8 1 14 23 (@triangle 8 1 14 23 1 (by decide) (by decide) m8_124) (@triangle 8 1 14 23 2 (by decide) (by decide) m8_125) <|
  @step_up 8 1 14 24 (@triangle 8 1 14 24 1 (by decide) (by decide) m8_126) (@triangle 8 1 14 24 2 (by decide) (by decide) m8_127) <|
  @step_up 8 1 14 25 (@triangle 8 1 14 25 1 (by decide) (by decide) m8_128) (@triangle 8 1 14 25 2 (by decide) (by decide) m8_129) <|
  @step_up 8 1 14 26 (@triangle 8 1 14 26 1 (by decide) (by decide) m8_130) (@triangle 8 1 14 26 2 (by decide) (by decide) m8_131) <|
  @step_up 8 1 14 27 (@triangle 8 1 14 27 1 (by decide) (by decide) m8_132) (@triangle 8 1 14 27 2 (by decide) (by decide) m8_133) <|
  @step_up 8 1 14 28 (@triangle 8 1 14 28 1 (by decide) (by decide) m8_134) (@triangle 8 1 14 28 2 (by decide) (by decide) m8_135) <|
  @step_up 8 1 14 29 (@triangle 8 1 14 29 1 (by decide) (by decide) m8_136) (@triangle 8 1 14 29 2 (by decide) (by decide) m8_137) <|
  (@high_out 8 1 14 30 (by decide) (by decide))
theorem edge8_14 : Tail 8 14 := strip (by decide) band8_14 edge8_15

theorem band8_13 : Above 8 1 13 18 :=
  @step_up 8 1 13 18 (@triangle 8 1 13 18 1 (by decide) (by decide) m8_92) (@triangle 8 1 13 18 2 (by decide) (by decide) m8_93) <|
  @step_up 8 1 13 19 (@triangle 8 1 13 19 1 (by decide) (by decide) m8_94) (@triangle 8 1 13 19 2 (by decide) (by decide) m8_95) <|
  @step_up 8 1 13 20 (@triangle 8 1 13 20 1 (by decide) (by decide) m8_96) (@triangle 8 1 13 20 2 (by decide) (by decide) m8_97) <|
  @step_up 8 1 13 21 (@triangle 8 1 13 21 1 (by decide) (by decide) m8_98) (@triangle 8 1 13 21 2 (by decide) (by decide) m8_99) <|
  @step_up 8 1 13 22 (@triangle 8 1 13 22 1 (by decide) (by decide) m8_100) (@triangle 8 1 13 22 2 (by decide) (by decide) m8_101) <|
  @step_up 8 1 13 23 (@triangle 8 1 13 23 1 (by decide) (by decide) m8_102) (@triangle 8 1 13 23 2 (by decide) (by decide) m8_103) <|
  @step_up 8 1 13 24 (@triangle 8 1 13 24 1 (by decide) (by decide) m8_104) (@triangle 8 1 13 24 2 (by decide) (by decide) m8_105) <|
  @step_up 8 1 13 25 (@triangle 8 1 13 25 1 (by decide) (by decide) m8_106) (@triangle 8 1 13 25 2 (by decide) (by decide) m8_107) <|
  @step_up 8 1 13 26 (@triangle 8 1 13 26 1 (by decide) (by decide) m8_108) (@triangle 8 1 13 26 2 (by decide) (by decide) m8_109) <|
  @step_up 8 1 13 27 (@triangle 8 1 13 27 1 (by decide) (by decide) m8_110) (@triangle 8 1 13 27 2 (by decide) (by decide) m8_111) <|
  @step_up 8 1 13 28 (@triangle 8 1 13 28 1 (by decide) (by decide) m8_112) (@triangle 8 1 13 28 2 (by decide) (by decide) m8_113) <|
  @step_up 8 1 13 29 (@triangle 8 1 13 29 1 (by decide) (by decide) m8_114) (@triangle 8 1 13 29 2 (by decide) (by decide) m8_115) <|
  (@high_out 8 1 13 30 (by decide) (by decide))
theorem edge8_13 : Tail 8 13 := strip (by decide) band8_13 edge8_14

theorem band8_12 : Above 8 1 12 16 :=
  @step_up 8 1 12 16 (@triangle 8 1 12 16 1 (by decide) (by decide) m8_64) (@triangle 8 1 12 16 2 (by decide) (by decide) m8_65) <|
  @step_up 8 1 12 17 (@triangle 8 1 12 17 1 (by decide) (by decide) m8_66) (@triangle 8 1 12 17 2 (by decide) (by decide) m8_67) <|
  @step_up 8 1 12 18 (@triangle 8 1 12 18 1 (by decide) (by decide) m8_68) (@triangle 8 1 12 18 2 (by decide) (by decide) m8_69) <|
  @step_up 8 1 12 19 (@triangle 8 1 12 19 1 (by decide) (by decide) m8_70) (@triangle 8 1 12 19 2 (by decide) (by decide) m8_71) <|
  @step_up 8 1 12 20 (@triangle 8 1 12 20 1 (by decide) (by decide) m8_72) (@triangle 8 1 12 20 2 (by decide) (by decide) m8_73) <|
  @step_up 8 1 12 21 (@triangle 8 1 12 21 1 (by decide) (by decide) m8_74) (@triangle 8 1 12 21 2 (by decide) (by decide) m8_75) <|
  @step_up 8 1 12 22 (@triangle 8 1 12 22 1 (by decide) (by decide) m8_76) (@triangle 8 1 12 22 2 (by decide) (by decide) m8_77) <|
  @step_up 8 1 12 23 (@triangle 8 1 12 23 1 (by decide) (by decide) m8_78) (@triangle 8 1 12 23 2 (by decide) (by decide) m8_79) <|
  @step_up 8 1 12 24 (@triangle 8 1 12 24 1 (by decide) (by decide) m8_80) (@triangle 8 1 12 24 2 (by decide) (by decide) m8_81) <|
  @step_up 8 1 12 25 (@triangle 8 1 12 25 1 (by decide) (by decide) m8_82) (@triangle 8 1 12 25 2 (by decide) (by decide) m8_83) <|
  @step_up 8 1 12 26 (@triangle 8 1 12 26 1 (by decide) (by decide) m8_84) (@triangle 8 1 12 26 2 (by decide) (by decide) m8_85) <|
  @step_up 8 1 12 27 (@triangle 8 1 12 27 1 (by decide) (by decide) m8_86) (@triangle 8 1 12 27 2 (by decide) (by decide) m8_87) <|
  @step_up 8 1 12 28 (@triangle 8 1 12 28 1 (by decide) (by decide) m8_88) (@triangle 8 1 12 28 2 (by decide) (by decide) m8_89) <|
  @step_up 8 1 12 29 (@triangle 8 1 12 29 1 (by decide) (by decide) m8_90) (@triangle 8 1 12 29 2 (by decide) (by decide) m8_91) <|
  (@high_out 8 1 12 30 (by decide) (by decide))
theorem edge8_12 : Tail 8 12 := strip (by decide) band8_12 edge8_13

theorem band8_11 : Above 8 1 11 15 :=
  @step_up 8 1 11 15 (@triangle 8 1 11 15 1 (by decide) (by decide) m8_34) (@triangle 8 1 11 15 2 (by decide) (by decide) m8_35) <|
  @step_up 8 1 11 16 (@triangle 8 1 11 16 1 (by decide) (by decide) m8_36) (@triangle 8 1 11 16 2 (by decide) (by decide) m8_37) <|
  @step_up 8 1 11 17 (@triangle 8 1 11 17 1 (by decide) (by decide) m8_38) (@triangle 8 1 11 17 2 (by decide) (by decide) m8_39) <|
  @step_up 8 1 11 18 (@triangle 8 1 11 18 1 (by decide) (by decide) m8_40) (@triangle 8 1 11 18 2 (by decide) (by decide) m8_41) <|
  @step_up 8 1 11 19 (@triangle 8 1 11 19 1 (by decide) (by decide) m8_42) (@triangle 8 1 11 19 2 (by decide) (by decide) m8_43) <|
  @step_up 8 1 11 20 (@triangle 8 1 11 20 1 (by decide) (by decide) m8_44) (@triangle 8 1 11 20 2 (by decide) (by decide) m8_45) <|
  @step_up 8 1 11 21 (@triangle 8 1 11 21 1 (by decide) (by decide) m8_46) (@triangle 8 1 11 21 2 (by decide) (by decide) m8_47) <|
  @step_up 8 1 11 22 (@triangle 8 1 11 22 1 (by decide) (by decide) m8_48) (@triangle 8 1 11 22 2 (by decide) (by decide) m8_49) <|
  @step_up 8 1 11 23 (@triangle 8 1 11 23 1 (by decide) (by decide) m8_50) (@triangle 8 1 11 23 2 (by decide) (by decide) m8_51) <|
  @step_up 8 1 11 24 (@triangle 8 1 11 24 1 (by decide) (by decide) m8_52) (@triangle 8 1 11 24 2 (by decide) (by decide) m8_53) <|
  @step_up 8 1 11 25 (@triangle 8 1 11 25 1 (by decide) (by decide) m8_54) (@triangle 8 1 11 25 2 (by decide) (by decide) m8_55) <|
  @step_up 8 1 11 26 (@triangle 8 1 11 26 1 (by decide) (by decide) m8_56) (@triangle 8 1 11 26 2 (by decide) (by decide) m8_57) <|
  @step_up 8 1 11 27 (@triangle 8 1 11 27 1 (by decide) (by decide) m8_58) (@triangle 8 1 11 27 2 (by decide) (by decide) m8_59) <|
  @step_up 8 1 11 28 (@triangle 8 1 11 28 1 (by decide) (by decide) m8_60) (@triangle 8 1 11 28 2 (by decide) (by decide) m8_61) <|
  @step_up 8 1 11 29 (@triangle 8 1 11 29 1 (by decide) (by decide) m8_62) (@triangle 8 1 11 29 2 (by decide) (by decide) m8_63) <|
  (@high_out 8 1 11 30 (by decide) (by decide))
theorem edge8_11 : Tail 8 11 := strip (by decide) band8_11 edge8_12

theorem band8_10 : Above 8 1 10 13 :=
  @step_up 8 1 10 13 (@triangle 8 1 10 13 1 (by decide) (by decide) m8_0) (@triangle 8 1 10 13 2 (by decide) (by decide) m8_1) <|
  @step_up 8 1 10 14 (@triangle 8 1 10 14 1 (by decide) (by decide) m8_2) (@triangle 8 1 10 14 2 (by decide) (by decide) m8_3) <|
  @step_up 8 1 10 15 (@triangle 8 1 10 15 1 (by decide) (by decide) m8_4) (@triangle 8 1 10 15 2 (by decide) (by decide) m8_5) <|
  @step_up 8 1 10 16 (@triangle 8 1 10 16 1 (by decide) (by decide) m8_6) (@triangle 8 1 10 16 2 (by decide) (by decide) m8_7) <|
  @step_up 8 1 10 17 (@triangle 8 1 10 17 1 (by decide) (by decide) m8_8) (@triangle 8 1 10 17 2 (by decide) (by decide) m8_9) <|
  @step_up 8 1 10 18 (@triangle 8 1 10 18 1 (by decide) (by decide) m8_10) (@triangle 8 1 10 18 2 (by decide) (by decide) m8_11) <|
  @step_up 8 1 10 19 (@triangle 8 1 10 19 1 (by decide) (by decide) m8_12) (@triangle 8 1 10 19 2 (by decide) (by decide) m8_13) <|
  @step_up 8 1 10 20 (@triangle 8 1 10 20 1 (by decide) (by decide) m8_14) (@triangle 8 1 10 20 2 (by decide) (by decide) m8_15) <|
  @step_up 8 1 10 21 (@triangle 8 1 10 21 1 (by decide) (by decide) m8_16) (@triangle 8 1 10 21 2 (by decide) (by decide) m8_17) <|
  @step_up 8 1 10 22 (@triangle 8 1 10 22 1 (by decide) (by decide) m8_18) (@triangle 8 1 10 22 2 (by decide) (by decide) m8_19) <|
  @step_up 8 1 10 23 (@triangle 8 1 10 23 1 (by decide) (by decide) m8_20) (@triangle 8 1 10 23 2 (by decide) (by decide) m8_21) <|
  @step_up 8 1 10 24 (@triangle 8 1 10 24 1 (by decide) (by decide) m8_22) (@triangle 8 1 10 24 2 (by decide) (by decide) m8_23) <|
  @step_up 8 1 10 25 (@triangle 8 1 10 25 1 (by decide) (by decide) m8_24) (@triangle 8 1 10 25 2 (by decide) (by decide) m8_25) <|
  @step_up 8 1 10 26 (@triangle 8 1 10 26 1 (by decide) (by decide) m8_26) (@triangle 8 1 10 26 2 (by decide) (by decide) m8_27) <|
  @step_up 8 1 10 27 (@triangle 8 1 10 27 1 (by decide) (by decide) m8_28) (@triangle 8 1 10 27 2 (by decide) (by decide) m8_29) <|
  @step_up 8 1 10 28 (@triangle 8 1 10 28 1 (by decide) (by decide) m8_30) (@triangle 8 1 10 28 2 (by decide) (by decide) m8_31) <|
  @step_up 8 1 10 29 (@triangle 8 1 10 29 1 (by decide) (by decide) m8_32) (@triangle 8 1 10 29 2 (by decide) (by decide) m8_33) <|
  (@high_out 8 1 10 30 (by decide) (by decide))
theorem edge8_10 : Tail 8 10 := strip (by decide) band8_10 edge8_11

theorem band8_9 : Above 8 1 9 12 :=
  @step_up 8 1 9 12 (@triangle 8 1 9 12 1 (by decide) (by decide) m8_326) (@triangle 8 1 9 12 2 (by decide) (by decide) m8_327) <|
  @step_up 8 1 9 13 (@triangle 8 1 9 13 1 (by decide) (by decide) m8_328) (@triangle 8 1 9 13 2 (by decide) (by decide) m8_329) <|
  @step_up 8 1 9 14 (@triangle 8 1 9 14 1 (by decide) (by decide) m8_330) (@triangle 8 1 9 14 2 (by decide) (by decide) m8_331) <|
  @step_up 8 1 9 15 (@triangle 8 1 9 15 1 (by decide) (by decide) m8_332) (@triangle 8 1 9 15 2 (by decide) (by decide) m8_333) <|
  @step_up 8 1 9 16 (@triangle 8 1 9 16 1 (by decide) (by decide) m8_334) (@triangle 8 1 9 16 2 (by decide) (by decide) m8_335) <|
  @step_up 8 1 9 17 (@triangle 8 1 9 17 1 (by decide) (by decide) m8_336) (@triangle 8 1 9 17 2 (by decide) (by decide) m8_337) <|
  @step_up 8 1 9 18 (@triangle 8 1 9 18 1 (by decide) (by decide) m8_338) (@triangle 8 1 9 18 2 (by decide) (by decide) m8_339) <|
  @step_up 8 1 9 19 (@triangle 8 1 9 19 1 (by decide) (by decide) m8_340) (@triangle 8 1 9 19 2 (by decide) (by decide) m8_341) <|
  @step_up 8 1 9 20 (@triangle 8 1 9 20 1 (by decide) (by decide) m8_342) (@triangle 8 1 9 20 2 (by decide) (by decide) m8_343) <|
  @step_up 8 1 9 21 (@triangle 8 1 9 21 1 (by decide) (by decide) m8_344) (@triangle 8 1 9 21 2 (by decide) (by decide) m8_345) <|
  @step_up 8 1 9 22 (@triangle 8 1 9 22 1 (by decide) (by decide) m8_346) (@triangle 8 1 9 22 2 (by decide) (by decide) m8_347) <|
  @step_up 8 1 9 23 (@triangle 8 1 9 23 1 (by decide) (by decide) m8_348) (@triangle 8 1 9 23 2 (by decide) (by decide) m8_349) <|
  @step_up 8 1 9 24 (@triangle 8 1 9 24 1 (by decide) (by decide) m8_350) (@triangle 8 1 9 24 2 (by decide) (by decide) m8_351) <|
  @step_up 8 1 9 25 (@triangle 8 1 9 25 1 (by decide) (by decide) m8_352) (@triangle 8 1 9 25 2 (by decide) (by decide) m8_353) <|
  @step_up 8 1 9 26 (@triangle 8 1 9 26 1 (by decide) (by decide) m8_354) (@triangle 8 1 9 26 2 (by decide) (by decide) m8_355) <|
  (@only_three 8 1 9 27 93 (by decide) (by decide) m8_439)
theorem edge8_9 : Tail 8 9 := strip (by decide) band8_9 edge8_10

theorem band8_8 : Above 8 1 8 11 :=
  @step_up 8 1 8 11 (@triangle 8 1 8 11 1 (by decide) (by decide) m8_300) (@triangle 8 1 8 11 2 (by decide) (by decide) m8_301) <|
  @step_up 8 1 8 12 (@triangle 8 1 8 12 1 (by decide) (by decide) m8_302) (@triangle 8 1 8 12 2 (by decide) (by decide) m8_303) <|
  @step_up 8 1 8 13 (@triangle 8 1 8 13 1 (by decide) (by decide) m8_304) (@triangle 8 1 8 13 2 (by decide) (by decide) m8_305) <|
  @step_up 8 1 8 14 (@triangle 8 1 8 14 1 (by decide) (by decide) m8_306) (@triangle 8 1 8 14 2 (by decide) (by decide) m8_307) <|
  @step_up 8 1 8 15 (@triangle 8 1 8 15 1 (by decide) (by decide) m8_308) (@triangle 8 1 8 15 2 (by decide) (by decide) m8_309) <|
  @step_up 8 1 8 16 (@triangle 8 1 8 16 1 (by decide) (by decide) m8_310) (@triangle 8 1 8 16 2 (by decide) (by decide) m8_311) <|
  @step_up 8 1 8 17 (@triangle 8 1 8 17 1 (by decide) (by decide) m8_312) (@triangle 8 1 8 17 2 (by decide) (by decide) m8_313) <|
  @step_up 8 1 8 18 (@triangle 8 1 8 18 1 (by decide) (by decide) m8_314) (@triangle 8 1 8 18 2 (by decide) (by decide) m8_315) <|
  @step_up 8 1 8 19 (@triangle 8 1 8 19 1 (by decide) (by decide) m8_316) (@triangle 8 1 8 19 2 (by decide) (by decide) m8_317) <|
  @step_up 8 1 8 20 (@triangle 8 1 8 20 1 (by decide) (by decide) m8_318) (@triangle 8 1 8 20 2 (by decide) (by decide) m8_319) <|
  @step_up 8 1 8 21 (@triangle 8 1 8 21 1 (by decide) (by decide) m8_320) (@triangle 8 1 8 21 2 (by decide) (by decide) m8_321) <|
  @step_up 8 1 8 22 (@triangle 8 1 8 22 1 (by decide) (by decide) m8_322) (@triangle 8 1 8 22 2 (by decide) (by decide) m8_323) <|
  @step_up 8 1 8 23 (@triangle 8 1 8 23 1 (by decide) (by decide) m8_324) (@triangle 8 1 8 23 2 (by decide) (by decide) m8_325) <|
  (@only_three 8 1 8 24 83 (by decide) (by decide) m8_438)
theorem edge8_8 : Tail 8 8 := strip (by decide) band8_8 edge8_9

theorem band8_7 : Above 8 1 7 9 :=
  @step_up 8 1 7 9 (@triangle 8 1 7 9 1 (by decide) (by decide) m8_298) (@triangle 8 1 7 9 2 (by decide) (by decide) m8_299) <|
  @step_up 8 1 7 10 (@triangle 8 1 7 10 1 (by decide) (by decide) m8_276) (@triangle 8 1 7 10 2 (by decide) (by decide) m8_277) <|
  @step_up 8 1 7 11 (@triangle 8 1 7 11 1 (by decide) (by decide) m8_278) (@triangle 8 1 7 11 2 (by decide) (by decide) m8_279) <|
  @step_up 8 1 7 12 (@triangle 8 1 7 12 1 (by decide) (by decide) m8_280) (@triangle 8 1 7 12 2 (by decide) (by decide) m8_281) <|
  @step_up 8 1 7 13 (@triangle 8 1 7 13 1 (by decide) (by decide) m8_282) (@triangle 8 1 7 13 2 (by decide) (by decide) m8_283) <|
  @step_up 8 1 7 14 (@triangle 8 1 7 14 1 (by decide) (by decide) m8_284) (@triangle 8 1 7 14 2 (by decide) (by decide) m8_285) <|
  @step_up 8 1 7 15 (@triangle 8 1 7 15 1 (by decide) (by decide) m8_286) (@triangle 8 1 7 15 2 (by decide) (by decide) m8_287) <|
  @step_up 8 1 7 16 (@triangle 8 1 7 16 1 (by decide) (by decide) m8_288) (@triangle 8 1 7 16 2 (by decide) (by decide) m8_289) <|
  @step_up 8 1 7 17 (@triangle 8 1 7 17 1 (by decide) (by decide) m8_290) (@triangle 8 1 7 17 2 (by decide) (by decide) m8_291) <|
  @step_up 8 1 7 18 (@triangle 8 1 7 18 1 (by decide) (by decide) m8_292) (@triangle 8 1 7 18 2 (by decide) (by decide) m8_293) <|
  @step_up 8 1 7 19 (@triangle 8 1 7 19 1 (by decide) (by decide) m8_294) (@triangle 8 1 7 19 2 (by decide) (by decide) m8_295) <|
  @step_up 8 1 7 20 (@triangle 8 1 7 20 1 (by decide) (by decide) m8_296) (@triangle 8 1 7 20 2 (by decide) (by decide) m8_297) <|
  (@only_three 8 1 7 21 72 (by decide) (by decide) m8_437)
theorem edge8_7 : Tail 8 7 := strip (by decide) band8_7 edge8_8

theorem band8_6 : Above 8 1 6 8 :=
  @step_up 8 1 6 8 (@triangle 8 1 6 8 1 (by decide) (by decide) m8_272) (@triangle 8 1 6 8 2 (by decide) (by decide) m8_273) <|
  @step_up 8 1 6 9 (@triangle 8 1 6 9 1 (by decide) (by decide) m8_274) (@triangle 8 1 6 9 2 (by decide) (by decide) m8_275) <|
  @step_up 8 1 6 10 (@triangle 8 1 6 10 1 (by decide) (by decide) m8_256) (@triangle 8 1 6 10 2 (by decide) (by decide) m8_257) <|
  @step_up 8 1 6 11 (@triangle 8 1 6 11 1 (by decide) (by decide) m8_258) (@triangle 8 1 6 11 2 (by decide) (by decide) m8_259) <|
  @step_up 8 1 6 12 (@triangle 8 1 6 12 1 (by decide) (by decide) m8_260) (@triangle 8 1 6 12 2 (by decide) (by decide) m8_261) <|
  @step_up 8 1 6 13 (@triangle 8 1 6 13 1 (by decide) (by decide) m8_262) (@triangle 8 1 6 13 2 (by decide) (by decide) m8_263) <|
  @step_up 8 1 6 14 (@triangle 8 1 6 14 1 (by decide) (by decide) m8_264) (@triangle 8 1 6 14 2 (by decide) (by decide) m8_265) <|
  @step_up 8 1 6 15 (@triangle 8 1 6 15 1 (by decide) (by decide) m8_266) (@triangle 8 1 6 15 2 (by decide) (by decide) m8_267) <|
  @step_up 8 1 6 16 (@triangle 8 1 6 16 1 (by decide) (by decide) m8_268) (@triangle 8 1 6 16 2 (by decide) (by decide) m8_269) <|
  @step_up 8 1 6 17 (@triangle 8 1 6 17 1 (by decide) (by decide) m8_270) (@triangle 8 1 6 17 2 (by decide) (by decide) m8_271) <|
  (@only_three 8 1 6 18 62 (by decide) (by decide) m8_436)
theorem edge8_6 : Tail 8 6 := strip (by decide) band8_6 edge8_7

theorem band8_5 : Above 8 1 5 6 :=
  @step_up 8 1 5 6 (@triangle 8 1 5 6 1 (by decide) (by decide) m8_248) (@triangle 8 1 5 6 2 (by decide) (by decide) m8_249) <|
  @step_up 8 1 5 7 (@triangle 8 1 5 7 1 (by decide) (by decide) m8_250) (@triangle 8 1 5 7 2 (by decide) (by decide) m8_251) <|
  @step_up 8 1 5 8 (@triangle 8 1 5 8 1 (by decide) (by decide) m8_252) (@triangle 8 1 5 8 2 (by decide) (by decide) m8_253) <|
  @step_up 8 1 5 9 (@triangle 8 1 5 9 1 (by decide) (by decide) m8_254) (@triangle 8 1 5 9 2 (by decide) (by decide) m8_255) <|
  @step_up 8 1 5 10 (@triangle 8 1 5 10 1 (by decide) (by decide) m8_238) (@triangle 8 1 5 10 2 (by decide) (by decide) m8_239) <|
  @step_up 8 1 5 11 (@triangle 8 1 5 11 1 (by decide) (by decide) m8_240) (@triangle 8 1 5 11 2 (by decide) (by decide) m8_241) <|
  @step_up 8 1 5 12 (@triangle 8 1 5 12 1 (by decide) (by decide) m8_242) (@triangle 8 1 5 12 2 (by decide) (by decide) m8_243) <|
  @step_up 8 1 5 13 (@triangle 8 1 5 13 1 (by decide) (by decide) m8_244) (@triangle 8 1 5 13 2 (by decide) (by decide) m8_245) <|
  @step_up 8 1 5 14 (@triangle 8 1 5 14 1 (by decide) (by decide) m8_246) (@triangle 8 1 5 14 2 (by decide) (by decide) m8_247) <|
  (@only_three 8 1 5 15 51 (by decide) (by decide) m8_435)
theorem edge8_5 : Tail 8 5 := strip (by decide) band8_5 edge8_6

theorem band8_4 : Above 8 1 4 5 :=
  @step_up 8 1 4 5 (@triangle 8 1 4 5 1 (by decide) (by decide) m8_228) (@triangle 8 1 4 5 2 (by decide) (by decide) m8_229) <|
  @step_up 8 1 4 6 (@triangle 8 1 4 6 1 (by decide) (by decide) m8_230) (@triangle 8 1 4 6 2 (by decide) (by decide) m8_231) <|
  @step_up 8 1 4 7 (@triangle 8 1 4 7 1 (by decide) (by decide) m8_232) (@triangle 8 1 4 7 2 (by decide) (by decide) m8_233) <|
  @step_up 8 1 4 8 (@triangle 8 1 4 8 1 (by decide) (by decide) m8_234) (@triangle 8 1 4 8 2 (by decide) (by decide) m8_235) <|
  @step_up 8 1 4 9 (@triangle 8 1 4 9 1 (by decide) (by decide) m8_236) (@triangle 8 1 4 9 2 (by decide) (by decide) m8_237) <|
  @step_up 8 1 4 10 (@triangle 8 1 4 10 1 (by decide) (by decide) m8_224) (@triangle 8 1 4 10 2 (by decide) (by decide) m8_225) <|
  @step_up 8 1 4 11 (@triangle 8 1 4 11 1 (by decide) (by decide) m8_226) (@triangle 8 1 4 11 2 (by decide) (by decide) m8_227) <|
  (@only_three 8 1 4 12 41 (by decide) (by decide) m8_434)
theorem edge8_4 : Tail 8 4 := strip (by decide) band8_4 edge8_5

theorem band8_3 : Above 8 1 3 4 :=
  @step_up 8 1 3 4 (@split_one 8 1 3 4 (@triangle 8 2 6 8 1 (by decide) (by decide) m8_408) (@triangle 8 2 7 9 1 (by decide) (by decide) m8_413) (@triangle 8 2 6 9 1 (by decide) (by decide) m8_409) (@triangle 8 2 6 9 2 (by decide) (by decide) m8_410)) (@triangle 8 1 3 4 2 (by decide) (by decide) m8_217) <|
  @step_up 8 1 3 5 (@split_one 8 1 3 5 (@triangle 8 2 6 10 1 (by decide) (by decide) m8_402) (@triangle 8 2 7 11 1 (by decide) (by decide) m8_411) (@triangle 8 2 6 11 1 (by decide) (by decide) m8_403) (@triangle 8 2 6 11 2 (by decide) (by decide) m8_404)) (@triangle 8 1 3 5 2 (by decide) (by decide) m8_218) <|
  @step_up 8 1 3 6 (@split_one 8 1 3 6 (@triangle 8 2 6 12 1 (by decide) (by decide) m8_405) (@triangle 8 2 7 13 1 (by decide) (by decide) m8_412) (@triangle 8 2 6 13 1 (by decide) (by decide) m8_406) (@triangle 8 2 6 13 2 (by decide) (by decide) m8_407)) (@triangle 8 1 3 6 2 (by decide) (by decide) m8_219) <|
  @step_up 8 1 3 7 (@triangle 8 1 3 7 1 (by decide) (by decide) m8_220) (@triangle 8 1 3 7 2 (by decide) (by decide) m8_221) <|
  @step_up 8 1 3 8 (@triangle 8 1 3 8 1 (by decide) (by decide) m8_222) (@triangle 8 1 3 8 2 (by decide) (by decide) m8_223) <|
  (@only_three 8 1 3 9 30 (by decide) (by decide) m8_433)
theorem edge8_3 : Tail 8 3 := strip (by decide) band8_3 edge8_4

theorem band8_2 : Above 8 1 2 2 :=
  @step_up 8 1 2 2 (@split_one 8 1 2 2 (@low_out 8 2 4 4 1 (by decide) (by decide)) (@low_out 8 2 5 5 1 (by decide) (by decide)) (@triangle 8 2 4 5 1 (by decide) (by decide) m8_380) (@triangle 8 2 4 5 2 (by decide) (by decide) m8_381)) (@split_two 8 1 2 2 (@low_out 8 2 4 4 2 (by decide) (by decide)) (@low_out 8 2 5 5 2 (by decide) (by decide)) (@low_out 8 2 5 4 1 (by decide) (by decide)) (@low_out 8 2 5 4 2 (by decide) (by decide))) <|
  @step_up 8 1 2 3 (@split_one 8 1 2 3 (@triangle 8 2 4 6 1 (by decide) (by decide) m8_382) (@triangle 8 2 5 7 1 (by decide) (by decide) m8_397) (@triangle 8 2 4 7 1 (by decide) (by decide) m8_383) (@triangle 8 2 4 7 2 (by decide) (by decide) m8_384)) (@triangle 8 1 2 3 2 (by decide) (by decide) m8_214) <|
  @step_up 8 1 2 4 (@split_one 8 1 2 4 (@triangle 8 2 4 8 1 (by decide) (by decide) m8_385) (@triangle 8 2 5 9 1 (by decide) (by decide) m8_400) (@triangle 8 2 4 9 1 (by decide) (by decide) m8_387) (@triangle 8 2 4 9 2 (by decide) (by decide) m8_388)) (@split_two 8 1 2 4 (@triangle 8 2 4 8 2 (by decide) (by decide) m8_386) (@triangle 8 2 5 9 2 (by decide) (by decide) m8_401) (@triangle 8 2 5 8 1 (by decide) (by decide) m8_398) (@triangle 8 2 5 8 2 (by decide) (by decide) m8_399)) <|
  @step_up 8 1 2 5 (@split_one 8 1 2 5 (@triangle 8 2 4 10 1 (by decide) (by decide) m8_372) (@triangle 8 2 5 11 1 (by decide) (by decide) m8_391) (@triangle 8 2 4 11 1 (by decide) (by decide) m8_374) (@triangle 8 2 4 11 2 (by decide) (by decide) m8_375)) (@split_two 8 1 2 5 (@triangle 8 2 4 10 2 (by decide) (by decide) m8_373) (@triangle 8 2 5 11 2 (by decide) (by decide) m8_392) (@triangle 8 2 5 10 1 (by decide) (by decide) m8_389) (@triangle 8 2 5 10 2 (by decide) (by decide) m8_390)) <|
  @step_up 8 1 2 6 (@split_one 8 1 2 6 (@triangle 8 2 4 12 1 (by decide) (by decide) m8_376) (@triangle 8 2 5 13 1 (by decide) (by decide) m8_395) (@triangle 8 2 4 13 1 (by decide) (by decide) m8_378) (@triangle 8 2 4 13 2 (by decide) (by decide) m8_379)) (@split_two 8 1 2 6 (@triangle 8 2 4 12 2 (by decide) (by decide) m8_377) (@triangle 8 2 5 13 2 (by decide) (by decide) m8_396) (@triangle 8 2 5 12 1 (by decide) (by decide) m8_393) (@triangle 8 2 5 12 2 (by decide) (by decide) m8_394)) <|
  @step_up 8 1 2 7 (@triangle 8 1 2 7 1 (by decide) (by decide) m8_215) (@triangle 8 1 2 7 2 (by decide) (by decide) m8_216) <|
  (@only_three 8 1 2 8 27 (by decide) (by decide) m8_432)
theorem edge8_2 : Tail 8 2 := strip (by decide) band8_2 edge8_3

theorem band8_1 : Above 8 1 1 1 :=
  @step_up 8 1 1 1 (@split_one 8 1 1 1 (@split_one 8 2 2 2 (@low_out 8 4 4 4 1 (by decide) (by decide)) (@low_out 8 4 5 5 1 (by decide) (by decide)) (@triangle 8 4 4 5 1 (by decide) (by decide) m8_414) (@triangle 8 4 4 5 2 (by decide) (by decide) m8_415)) (@low_out 8 2 3 3 1 (by decide) (by decide)) (@triangle 8 2 2 3 1 (by decide) (by decide) m8_356) (@triangle 8 2 2 3 2 (by decide) (by decide) m8_357)) (@split_two 8 1 1 1 (@split_two 8 2 2 2 (@low_out 8 4 4 4 2 (by decide) (by decide)) (@low_out 8 4 5 5 2 (by decide) (by decide)) (@low_out 8 4 5 4 1 (by decide) (by decide)) (@low_out 8 4 5 4 2 (by decide) (by decide))) (@low_out 8 2 3 3 2 (by decide) (by decide)) (@low_out 8 2 3 2 1 (by decide) (by decide)) (@low_out 8 2 3 2 2 (by decide) (by decide))) <|
  @step_up 8 1 1 2 (@split_one 8 1 1 2 (@triangle 8 2 2 4 1 (by decide) (by decide) m8_358) (@triangle 8 2 3 5 1 (by decide) (by decide) m8_364) (@triangle 8 2 2 5 1 (by decide) (by decide) m8_360) (@triangle 8 2 2 5 2 (by decide) (by decide) m8_361)) (@split_two 8 1 1 2 (@triangle 8 2 2 4 2 (by decide) (by decide) m8_359) (@triangle 8 2 3 5 2 (by decide) (by decide) m8_365) (@triangle 8 2 3 4 1 (by decide) (by decide) m8_362) (@triangle 8 2 3 4 2 (by decide) (by decide) m8_363)) <|
  @step_up 8 1 1 3 (@split_one 8 1 1 3 (Above.triangle (@only_three 8 2 2 6 20 (by decide) (by decide) m8_440)) (@triangle 8 2 3 7 1 (by decide) (by decide) m8_368) (Above.triangle (@only_three 8 2 2 7 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 7 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 3 (Above.triangle (@only_three 8 2 2 6 20 (by decide) (by decide) m8_440)) (@triangle 8 2 3 7 2 (by decide) (by decide) m8_369) (@triangle 8 2 3 6 1 (by decide) (by decide) m8_366) (@triangle 8 2 3 6 2 (by decide) (by decide) m8_367)) <|
  @step_up 8 1 1 4 (@split_one 8 1 1 4 (Above.triangle (@only_three 8 2 2 8 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 9 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 9 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 9 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 4 (Above.triangle (@only_three 8 2 2 8 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 9 30 (by decide) (by decide) m8_441)) (@triangle 8 2 3 8 1 (by decide) (by decide) m8_370) (@triangle 8 2 3 8 2 (by decide) (by decide) m8_371)) <|
  @step_up 8 1 1 5 (@split_one 8 1 1 5 (Above.triangle (@only_three 8 2 2 10 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 11 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 11 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 11 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 5 (Above.triangle (@only_three 8 2 2 10 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 11 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 10 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 10 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 6 (@split_one 8 1 1 6 (Above.triangle (@only_three 8 2 2 12 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 13 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 13 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 13 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 6 (Above.triangle (@only_three 8 2 2 12 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 13 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 12 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 12 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 7 (@split_one 8 1 1 7 (Above.triangle (@only_three 8 2 2 14 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 15 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 15 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 15 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 7 (Above.triangle (@only_three 8 2 2 14 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 15 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 14 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 14 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 8 (@split_one 8 1 1 8 (Above.triangle (@only_three 8 2 2 16 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 17 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 17 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 17 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 8 (Above.triangle (@only_three 8 2 2 16 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 17 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 16 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 16 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 9 (@split_one 8 1 1 9 (Above.triangle (@only_three 8 2 2 18 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 19 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 19 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 19 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 9 (Above.triangle (@only_three 8 2 2 18 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 19 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 18 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 18 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 10 (@split_one 8 1 1 10 (Above.triangle (@only_three 8 2 2 20 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 21 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 21 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 21 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 10 (Above.triangle (@only_three 8 2 2 20 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 21 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 20 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 20 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 11 (@split_one 8 1 1 11 (Above.triangle (@only_three 8 2 2 22 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 23 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 23 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 23 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 11 (Above.triangle (@only_three 8 2 2 22 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 23 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 22 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 22 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 12 (@split_one 8 1 1 12 (Above.triangle (@only_three 8 2 2 24 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 25 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 25 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 25 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 12 (Above.triangle (@only_three 8 2 2 24 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 25 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 24 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 24 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 13 (@split_one 8 1 1 13 (Above.triangle (@only_three 8 2 2 26 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 27 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 27 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 27 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 13 (Above.triangle (@only_three 8 2 2 26 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 27 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 26 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 26 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 14 (@split_one 8 1 1 14 (Above.triangle (@only_three 8 2 2 28 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 29 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 29 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 29 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 14 (Above.triangle (@only_three 8 2 2 28 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 29 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 28 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 28 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 15 (@split_one 8 1 1 15 (Above.triangle (@only_three 8 2 2 30 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 31 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 31 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 31 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 15 (Above.triangle (@only_three 8 2 2 30 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 31 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 30 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 30 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 16 (@split_one 8 1 1 16 (Above.triangle (@only_three 8 2 2 32 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 33 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 33 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 33 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 16 (Above.triangle (@only_three 8 2 2 32 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 33 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 32 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 32 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 17 (@split_one 8 1 1 17 (Above.triangle (@only_three 8 2 2 34 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 35 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 35 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 35 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 17 (Above.triangle (@only_three 8 2 2 34 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 35 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 34 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 34 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 18 (@split_one 8 1 1 18 (Above.triangle (@only_three 8 2 2 36 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 37 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 37 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 37 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 18 (Above.triangle (@only_three 8 2 2 36 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 37 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 36 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 36 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 19 (@split_one 8 1 1 19 (Above.triangle (@only_three 8 2 2 38 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 39 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 39 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 39 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 19 (Above.triangle (@only_three 8 2 2 38 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 39 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 38 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 38 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 20 (@split_one 8 1 1 20 (Above.triangle (@only_three 8 2 2 40 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 41 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 41 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 41 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 20 (Above.triangle (@only_three 8 2 2 40 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 41 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 40 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 40 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 21 (@split_one 8 1 1 21 (Above.triangle (@only_three 8 2 2 42 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 43 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 43 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 43 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 21 (Above.triangle (@only_three 8 2 2 42 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 43 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 42 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 42 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 22 (@split_one 8 1 1 22 (Above.triangle (@only_three 8 2 2 44 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 45 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 45 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 45 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 22 (Above.triangle (@only_three 8 2 2 44 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 45 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 44 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 44 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 23 (@split_one 8 1 1 23 (Above.triangle (@only_three 8 2 2 46 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 47 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 47 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 47 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 23 (Above.triangle (@only_three 8 2 2 46 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 47 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 46 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 46 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 24 (@split_one 8 1 1 24 (Above.triangle (@only_three 8 2 2 48 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 49 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 49 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 49 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 24 (Above.triangle (@only_three 8 2 2 48 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 49 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 48 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 48 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 25 (@split_one 8 1 1 25 (Above.triangle (@only_three 8 2 2 50 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 51 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 51 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 51 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 25 (Above.triangle (@only_three 8 2 2 50 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 51 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 50 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 50 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 26 (@split_one 8 1 1 26 (Above.triangle (@only_three 8 2 2 52 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 53 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 53 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 53 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 26 (Above.triangle (@only_three 8 2 2 52 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 53 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 52 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 52 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 27 (@split_one 8 1 1 27 (Above.triangle (@only_three 8 2 2 54 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 55 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 55 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 55 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 27 (Above.triangle (@only_three 8 2 2 54 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 55 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 54 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 54 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 28 (@split_one 8 1 1 28 (Above.triangle (@only_three 8 2 2 56 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 57 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 57 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 57 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 28 (Above.triangle (@only_three 8 2 2 56 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 57 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 56 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 56 30 (by decide) (by decide) m8_441))) <|
  @step_up 8 1 1 29 (@split_one 8 1 1 29 (Above.triangle (@only_three 8 2 2 58 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 59 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 2 59 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 2 59 20 (by decide) (by decide) m8_440))) (@split_two 8 1 1 29 (Above.triangle (@only_three 8 2 2 58 20 (by decide) (by decide) m8_440)) (Above.triangle (@only_three 8 2 3 59 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 58 30 (by decide) (by decide) m8_441)) (Above.triangle (@only_three 8 2 3 58 30 (by decide) (by decide) m8_441))) <|
  (@high_out 8 1 1 30 (by decide) (by decide))
theorem edge8_1 : Tail 8 1 := strip (by decide) band8_1 edge8_2

end Whitney.Maximum
