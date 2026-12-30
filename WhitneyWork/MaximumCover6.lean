import WhitneyLean
import WhitneyWork.MaximumCover
import WhitneyWork.MaximumN6B0
import WhitneyWork.MaximumN6B1
import WhitneyWork.MaximumN6B2
import WhitneyWork.MaximumN6B3
import WhitneyWork.MaximumN6B4
import WhitneyWork.MaximumN6B5

namespace Whitney.Maximum
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.style.longLine false
theorem edge6_22 : Tail 6 22 := end_strip (by decide)

theorem band6_21 : Above 6 1 21 31 :=
  @step_up 6 1 21 31 (@triangle 6 1 21 31 1 (by decide) (by decide) m6_230) (@triangle 6 1 21 31 2 (by decide) (by decide) m6_231) <|
  @step_up 6 1 21 32 (@triangle 6 1 21 32 1 (by decide) (by decide) m6_232) (@triangle 6 1 21 32 2 (by decide) (by decide) m6_233) <|
  (@high_out 6 1 21 33 (by decide) (by decide))
theorem edge6_21 : Tail 6 21 := strip (by decide) band6_21 edge6_22

theorem band6_20 : Above 6 1 20 30 :=
  @step_up 6 1 20 30 (@triangle 6 1 20 30 1 (by decide) (by decide) m6_224) (@triangle 6 1 20 30 2 (by decide) (by decide) m6_225) <|
  @step_up 6 1 20 31 (@triangle 6 1 20 31 1 (by decide) (by decide) m6_226) (@triangle 6 1 20 31 2 (by decide) (by decide) m6_227) <|
  @step_up 6 1 20 32 (@triangle 6 1 20 32 1 (by decide) (by decide) m6_228) (@triangle 6 1 20 32 2 (by decide) (by decide) m6_229) <|
  (@high_out 6 1 20 33 (by decide) (by decide))
theorem edge6_20 : Tail 6 20 := strip (by decide) band6_20 edge6_21

theorem band6_19 : Above 6 1 19 28 :=
  @step_up 6 1 19 28 (@triangle 6 1 19 28 1 (by decide) (by decide) m6_214) (@triangle 6 1 19 28 2 (by decide) (by decide) m6_215) <|
  @step_up 6 1 19 29 (@triangle 6 1 19 29 1 (by decide) (by decide) m6_216) (@triangle 6 1 19 29 2 (by decide) (by decide) m6_217) <|
  @step_up 6 1 19 30 (@triangle 6 1 19 30 1 (by decide) (by decide) m6_218) (@triangle 6 1 19 30 2 (by decide) (by decide) m6_219) <|
  @step_up 6 1 19 31 (@triangle 6 1 19 31 1 (by decide) (by decide) m6_220) (@triangle 6 1 19 31 2 (by decide) (by decide) m6_221) <|
  @step_up 6 1 19 32 (@triangle 6 1 19 32 1 (by decide) (by decide) m6_222) (@triangle 6 1 19 32 2 (by decide) (by decide) m6_223) <|
  (@high_out 6 1 19 33 (by decide) (by decide))
theorem edge6_19 : Tail 6 19 := strip (by decide) band6_19 edge6_20

theorem band6_18 : Above 6 1 18 27 :=
  @step_up 6 1 18 27 (@triangle 6 1 18 27 1 (by decide) (by decide) m6_202) (@triangle 6 1 18 27 2 (by decide) (by decide) m6_203) <|
  @step_up 6 1 18 28 (@triangle 6 1 18 28 1 (by decide) (by decide) m6_204) (@triangle 6 1 18 28 2 (by decide) (by decide) m6_205) <|
  @step_up 6 1 18 29 (@triangle 6 1 18 29 1 (by decide) (by decide) m6_206) (@triangle 6 1 18 29 2 (by decide) (by decide) m6_207) <|
  @step_up 6 1 18 30 (@triangle 6 1 18 30 1 (by decide) (by decide) m6_208) (@triangle 6 1 18 30 2 (by decide) (by decide) m6_209) <|
  @step_up 6 1 18 31 (@triangle 6 1 18 31 1 (by decide) (by decide) m6_210) (@triangle 6 1 18 31 2 (by decide) (by decide) m6_211) <|
  @step_up 6 1 18 32 (@triangle 6 1 18 32 1 (by decide) (by decide) m6_212) (@triangle 6 1 18 32 2 (by decide) (by decide) m6_213) <|
  (@high_out 6 1 18 33 (by decide) (by decide))
theorem edge6_18 : Tail 6 18 := strip (by decide) band6_18 edge6_19

theorem band6_17 : Above 6 1 17 25 :=
  @step_up 6 1 17 25 (@triangle 6 1 17 25 1 (by decide) (by decide) m6_186) (@triangle 6 1 17 25 2 (by decide) (by decide) m6_187) <|
  @step_up 6 1 17 26 (@triangle 6 1 17 26 1 (by decide) (by decide) m6_188) (@triangle 6 1 17 26 2 (by decide) (by decide) m6_189) <|
  @step_up 6 1 17 27 (@triangle 6 1 17 27 1 (by decide) (by decide) m6_190) (@triangle 6 1 17 27 2 (by decide) (by decide) m6_191) <|
  @step_up 6 1 17 28 (@triangle 6 1 17 28 1 (by decide) (by decide) m6_192) (@triangle 6 1 17 28 2 (by decide) (by decide) m6_193) <|
  @step_up 6 1 17 29 (@triangle 6 1 17 29 1 (by decide) (by decide) m6_194) (@triangle 6 1 17 29 2 (by decide) (by decide) m6_195) <|
  @step_up 6 1 17 30 (@triangle 6 1 17 30 1 (by decide) (by decide) m6_196) (@triangle 6 1 17 30 2 (by decide) (by decide) m6_197) <|
  @step_up 6 1 17 31 (@triangle 6 1 17 31 1 (by decide) (by decide) m6_198) (@triangle 6 1 17 31 2 (by decide) (by decide) m6_199) <|
  @step_up 6 1 17 32 (@triangle 6 1 17 32 1 (by decide) (by decide) m6_200) (@triangle 6 1 17 32 2 (by decide) (by decide) m6_201) <|
  (@high_out 6 1 17 33 (by decide) (by decide))
theorem edge6_17 : Tail 6 17 := strip (by decide) band6_17 edge6_18

theorem band6_16 : Above 6 1 16 24 :=
  @step_up 6 1 16 24 (@triangle 6 1 16 24 1 (by decide) (by decide) m6_168) (@triangle 6 1 16 24 2 (by decide) (by decide) m6_169) <|
  @step_up 6 1 16 25 (@triangle 6 1 16 25 1 (by decide) (by decide) m6_170) (@triangle 6 1 16 25 2 (by decide) (by decide) m6_171) <|
  @step_up 6 1 16 26 (@triangle 6 1 16 26 1 (by decide) (by decide) m6_172) (@triangle 6 1 16 26 2 (by decide) (by decide) m6_173) <|
  @step_up 6 1 16 27 (@triangle 6 1 16 27 1 (by decide) (by decide) m6_174) (@triangle 6 1 16 27 2 (by decide) (by decide) m6_175) <|
  @step_up 6 1 16 28 (@triangle 6 1 16 28 1 (by decide) (by decide) m6_176) (@triangle 6 1 16 28 2 (by decide) (by decide) m6_177) <|
  @step_up 6 1 16 29 (@triangle 6 1 16 29 1 (by decide) (by decide) m6_178) (@triangle 6 1 16 29 2 (by decide) (by decide) m6_179) <|
  @step_up 6 1 16 30 (@triangle 6 1 16 30 1 (by decide) (by decide) m6_180) (@triangle 6 1 16 30 2 (by decide) (by decide) m6_181) <|
  @step_up 6 1 16 31 (@triangle 6 1 16 31 1 (by decide) (by decide) m6_182) (@triangle 6 1 16 31 2 (by decide) (by decide) m6_183) <|
  @step_up 6 1 16 32 (@triangle 6 1 16 32 1 (by decide) (by decide) m6_184) (@triangle 6 1 16 32 2 (by decide) (by decide) m6_185) <|
  (@high_out 6 1 16 33 (by decide) (by decide))
theorem edge6_16 : Tail 6 16 := strip (by decide) band6_16 edge6_17

theorem band6_15 : Above 6 1 15 22 :=
  @step_up 6 1 15 22 (@triangle 6 1 15 22 1 (by decide) (by decide) m6_146) (@triangle 6 1 15 22 2 (by decide) (by decide) m6_147) <|
  @step_up 6 1 15 23 (@triangle 6 1 15 23 1 (by decide) (by decide) m6_148) (@triangle 6 1 15 23 2 (by decide) (by decide) m6_149) <|
  @step_up 6 1 15 24 (@triangle 6 1 15 24 1 (by decide) (by decide) m6_150) (@triangle 6 1 15 24 2 (by decide) (by decide) m6_151) <|
  @step_up 6 1 15 25 (@triangle 6 1 15 25 1 (by decide) (by decide) m6_152) (@triangle 6 1 15 25 2 (by decide) (by decide) m6_153) <|
  @step_up 6 1 15 26 (@triangle 6 1 15 26 1 (by decide) (by decide) m6_154) (@triangle 6 1 15 26 2 (by decide) (by decide) m6_155) <|
  @step_up 6 1 15 27 (@triangle 6 1 15 27 1 (by decide) (by decide) m6_156) (@triangle 6 1 15 27 2 (by decide) (by decide) m6_157) <|
  @step_up 6 1 15 28 (@triangle 6 1 15 28 1 (by decide) (by decide) m6_158) (@triangle 6 1 15 28 2 (by decide) (by decide) m6_159) <|
  @step_up 6 1 15 29 (@triangle 6 1 15 29 1 (by decide) (by decide) m6_160) (@triangle 6 1 15 29 2 (by decide) (by decide) m6_161) <|
  @step_up 6 1 15 30 (@triangle 6 1 15 30 1 (by decide) (by decide) m6_162) (@triangle 6 1 15 30 2 (by decide) (by decide) m6_163) <|
  @step_up 6 1 15 31 (@triangle 6 1 15 31 1 (by decide) (by decide) m6_164) (@triangle 6 1 15 31 2 (by decide) (by decide) m6_165) <|
  @step_up 6 1 15 32 (@triangle 6 1 15 32 1 (by decide) (by decide) m6_166) (@triangle 6 1 15 32 2 (by decide) (by decide) m6_167) <|
  (@high_out 6 1 15 33 (by decide) (by decide))
theorem edge6_15 : Tail 6 15 := strip (by decide) band6_15 edge6_16

theorem band6_14 : Above 6 1 14 21 :=
  @step_up 6 1 14 21 (@triangle 6 1 14 21 1 (by decide) (by decide) m6_122) (@triangle 6 1 14 21 2 (by decide) (by decide) m6_123) <|
  @step_up 6 1 14 22 (@triangle 6 1 14 22 1 (by decide) (by decide) m6_124) (@triangle 6 1 14 22 2 (by decide) (by decide) m6_125) <|
  @step_up 6 1 14 23 (@triangle 6 1 14 23 1 (by decide) (by decide) m6_126) (@triangle 6 1 14 23 2 (by decide) (by decide) m6_127) <|
  @step_up 6 1 14 24 (@triangle 6 1 14 24 1 (by decide) (by decide) m6_128) (@triangle 6 1 14 24 2 (by decide) (by decide) m6_129) <|
  @step_up 6 1 14 25 (@triangle 6 1 14 25 1 (by decide) (by decide) m6_130) (@triangle 6 1 14 25 2 (by decide) (by decide) m6_131) <|
  @step_up 6 1 14 26 (@triangle 6 1 14 26 1 (by decide) (by decide) m6_132) (@triangle 6 1 14 26 2 (by decide) (by decide) m6_133) <|
  @step_up 6 1 14 27 (@triangle 6 1 14 27 1 (by decide) (by decide) m6_134) (@triangle 6 1 14 27 2 (by decide) (by decide) m6_135) <|
  @step_up 6 1 14 28 (@triangle 6 1 14 28 1 (by decide) (by decide) m6_136) (@triangle 6 1 14 28 2 (by decide) (by decide) m6_137) <|
  @step_up 6 1 14 29 (@triangle 6 1 14 29 1 (by decide) (by decide) m6_138) (@triangle 6 1 14 29 2 (by decide) (by decide) m6_139) <|
  @step_up 6 1 14 30 (@triangle 6 1 14 30 1 (by decide) (by decide) m6_140) (@triangle 6 1 14 30 2 (by decide) (by decide) m6_141) <|
  @step_up 6 1 14 31 (@triangle 6 1 14 31 1 (by decide) (by decide) m6_142) (@triangle 6 1 14 31 2 (by decide) (by decide) m6_143) <|
  @step_up 6 1 14 32 (@triangle 6 1 14 32 1 (by decide) (by decide) m6_144) (@triangle 6 1 14 32 2 (by decide) (by decide) m6_145) <|
  (@high_out 6 1 14 33 (by decide) (by decide))
theorem edge6_14 : Tail 6 14 := strip (by decide) band6_14 edge6_15

theorem band6_13 : Above 6 1 13 19 :=
  @step_up 6 1 13 19 (@triangle 6 1 13 19 1 (by decide) (by decide) m6_94) (@triangle 6 1 13 19 2 (by decide) (by decide) m6_95) <|
  @step_up 6 1 13 20 (@triangle 6 1 13 20 1 (by decide) (by decide) m6_96) (@triangle 6 1 13 20 2 (by decide) (by decide) m6_97) <|
  @step_up 6 1 13 21 (@triangle 6 1 13 21 1 (by decide) (by decide) m6_98) (@triangle 6 1 13 21 2 (by decide) (by decide) m6_99) <|
  @step_up 6 1 13 22 (@triangle 6 1 13 22 1 (by decide) (by decide) m6_100) (@triangle 6 1 13 22 2 (by decide) (by decide) m6_101) <|
  @step_up 6 1 13 23 (@triangle 6 1 13 23 1 (by decide) (by decide) m6_102) (@triangle 6 1 13 23 2 (by decide) (by decide) m6_103) <|
  @step_up 6 1 13 24 (@triangle 6 1 13 24 1 (by decide) (by decide) m6_104) (@triangle 6 1 13 24 2 (by decide) (by decide) m6_105) <|
  @step_up 6 1 13 25 (@triangle 6 1 13 25 1 (by decide) (by decide) m6_106) (@triangle 6 1 13 25 2 (by decide) (by decide) m6_107) <|
  @step_up 6 1 13 26 (@triangle 6 1 13 26 1 (by decide) (by decide) m6_108) (@triangle 6 1 13 26 2 (by decide) (by decide) m6_109) <|
  @step_up 6 1 13 27 (@triangle 6 1 13 27 1 (by decide) (by decide) m6_110) (@triangle 6 1 13 27 2 (by decide) (by decide) m6_111) <|
  @step_up 6 1 13 28 (@triangle 6 1 13 28 1 (by decide) (by decide) m6_112) (@triangle 6 1 13 28 2 (by decide) (by decide) m6_113) <|
  @step_up 6 1 13 29 (@triangle 6 1 13 29 1 (by decide) (by decide) m6_114) (@triangle 6 1 13 29 2 (by decide) (by decide) m6_115) <|
  @step_up 6 1 13 30 (@triangle 6 1 13 30 1 (by decide) (by decide) m6_116) (@triangle 6 1 13 30 2 (by decide) (by decide) m6_117) <|
  @step_up 6 1 13 31 (@triangle 6 1 13 31 1 (by decide) (by decide) m6_118) (@triangle 6 1 13 31 2 (by decide) (by decide) m6_119) <|
  @step_up 6 1 13 32 (@triangle 6 1 13 32 1 (by decide) (by decide) m6_120) (@triangle 6 1 13 32 2 (by decide) (by decide) m6_121) <|
  (@high_out 6 1 13 33 (by decide) (by decide))
theorem edge6_13 : Tail 6 13 := strip (by decide) band6_13 edge6_14

theorem band6_12 : Above 6 1 12 18 :=
  @step_up 6 1 12 18 (@triangle 6 1 12 18 1 (by decide) (by decide) m6_64) (@triangle 6 1 12 18 2 (by decide) (by decide) m6_65) <|
  @step_up 6 1 12 19 (@triangle 6 1 12 19 1 (by decide) (by decide) m6_66) (@triangle 6 1 12 19 2 (by decide) (by decide) m6_67) <|
  @step_up 6 1 12 20 (@triangle 6 1 12 20 1 (by decide) (by decide) m6_68) (@triangle 6 1 12 20 2 (by decide) (by decide) m6_69) <|
  @step_up 6 1 12 21 (@triangle 6 1 12 21 1 (by decide) (by decide) m6_70) (@triangle 6 1 12 21 2 (by decide) (by decide) m6_71) <|
  @step_up 6 1 12 22 (@triangle 6 1 12 22 1 (by decide) (by decide) m6_72) (@triangle 6 1 12 22 2 (by decide) (by decide) m6_73) <|
  @step_up 6 1 12 23 (@triangle 6 1 12 23 1 (by decide) (by decide) m6_74) (@triangle 6 1 12 23 2 (by decide) (by decide) m6_75) <|
  @step_up 6 1 12 24 (@triangle 6 1 12 24 1 (by decide) (by decide) m6_76) (@triangle 6 1 12 24 2 (by decide) (by decide) m6_77) <|
  @step_up 6 1 12 25 (@triangle 6 1 12 25 1 (by decide) (by decide) m6_78) (@triangle 6 1 12 25 2 (by decide) (by decide) m6_79) <|
  @step_up 6 1 12 26 (@triangle 6 1 12 26 1 (by decide) (by decide) m6_80) (@triangle 6 1 12 26 2 (by decide) (by decide) m6_81) <|
  @step_up 6 1 12 27 (@triangle 6 1 12 27 1 (by decide) (by decide) m6_82) (@triangle 6 1 12 27 2 (by decide) (by decide) m6_83) <|
  @step_up 6 1 12 28 (@triangle 6 1 12 28 1 (by decide) (by decide) m6_84) (@triangle 6 1 12 28 2 (by decide) (by decide) m6_85) <|
  @step_up 6 1 12 29 (@triangle 6 1 12 29 1 (by decide) (by decide) m6_86) (@triangle 6 1 12 29 2 (by decide) (by decide) m6_87) <|
  @step_up 6 1 12 30 (@triangle 6 1 12 30 1 (by decide) (by decide) m6_88) (@triangle 6 1 12 30 2 (by decide) (by decide) m6_89) <|
  @step_up 6 1 12 31 (@triangle 6 1 12 31 1 (by decide) (by decide) m6_90) (@triangle 6 1 12 31 2 (by decide) (by decide) m6_91) <|
  @step_up 6 1 12 32 (@triangle 6 1 12 32 1 (by decide) (by decide) m6_92) (@triangle 6 1 12 32 2 (by decide) (by decide) m6_93) <|
  (@high_out 6 1 12 33 (by decide) (by decide))
theorem edge6_12 : Tail 6 12 := strip (by decide) band6_12 edge6_13

theorem band6_11 : Above 6 1 11 16 :=
  @step_up 6 1 11 16 (@triangle 6 1 11 16 1 (by decide) (by decide) m6_30) (@triangle 6 1 11 16 2 (by decide) (by decide) m6_31) <|
  @step_up 6 1 11 17 (@triangle 6 1 11 17 1 (by decide) (by decide) m6_32) (@triangle 6 1 11 17 2 (by decide) (by decide) m6_33) <|
  @step_up 6 1 11 18 (@triangle 6 1 11 18 1 (by decide) (by decide) m6_34) (@triangle 6 1 11 18 2 (by decide) (by decide) m6_35) <|
  @step_up 6 1 11 19 (@triangle 6 1 11 19 1 (by decide) (by decide) m6_36) (@triangle 6 1 11 19 2 (by decide) (by decide) m6_37) <|
  @step_up 6 1 11 20 (@triangle 6 1 11 20 1 (by decide) (by decide) m6_38) (@triangle 6 1 11 20 2 (by decide) (by decide) m6_39) <|
  @step_up 6 1 11 21 (@triangle 6 1 11 21 1 (by decide) (by decide) m6_40) (@triangle 6 1 11 21 2 (by decide) (by decide) m6_41) <|
  @step_up 6 1 11 22 (@triangle 6 1 11 22 1 (by decide) (by decide) m6_42) (@triangle 6 1 11 22 2 (by decide) (by decide) m6_43) <|
  @step_up 6 1 11 23 (@triangle 6 1 11 23 1 (by decide) (by decide) m6_44) (@triangle 6 1 11 23 2 (by decide) (by decide) m6_45) <|
  @step_up 6 1 11 24 (@triangle 6 1 11 24 1 (by decide) (by decide) m6_46) (@triangle 6 1 11 24 2 (by decide) (by decide) m6_47) <|
  @step_up 6 1 11 25 (@triangle 6 1 11 25 1 (by decide) (by decide) m6_48) (@triangle 6 1 11 25 2 (by decide) (by decide) m6_49) <|
  @step_up 6 1 11 26 (@triangle 6 1 11 26 1 (by decide) (by decide) m6_50) (@triangle 6 1 11 26 2 (by decide) (by decide) m6_51) <|
  @step_up 6 1 11 27 (@triangle 6 1 11 27 1 (by decide) (by decide) m6_52) (@triangle 6 1 11 27 2 (by decide) (by decide) m6_53) <|
  @step_up 6 1 11 28 (@triangle 6 1 11 28 1 (by decide) (by decide) m6_54) (@triangle 6 1 11 28 2 (by decide) (by decide) m6_55) <|
  @step_up 6 1 11 29 (@triangle 6 1 11 29 1 (by decide) (by decide) m6_56) (@triangle 6 1 11 29 2 (by decide) (by decide) m6_57) <|
  @step_up 6 1 11 30 (@triangle 6 1 11 30 1 (by decide) (by decide) m6_58) (@triangle 6 1 11 30 2 (by decide) (by decide) m6_59) <|
  @step_up 6 1 11 31 (@triangle 6 1 11 31 1 (by decide) (by decide) m6_60) (@triangle 6 1 11 31 2 (by decide) (by decide) m6_61) <|
  @step_up 6 1 11 32 (@triangle 6 1 11 32 1 (by decide) (by decide) m6_62) (@triangle 6 1 11 32 2 (by decide) (by decide) m6_63) <|
  (@high_out 6 1 11 33 (by decide) (by decide))
theorem edge6_11 : Tail 6 11 := strip (by decide) band6_11 edge6_12

theorem band6_10 : Above 6 1 10 15 :=
  @step_up 6 1 10 15 (@triangle 6 1 10 15 1 (by decide) (by decide) m6_0) (@triangle 6 1 10 15 2 (by decide) (by decide) m6_1) <|
  @step_up 6 1 10 16 (@triangle 6 1 10 16 1 (by decide) (by decide) m6_2) (@triangle 6 1 10 16 2 (by decide) (by decide) m6_3) <|
  @step_up 6 1 10 17 (@triangle 6 1 10 17 1 (by decide) (by decide) m6_4) (@triangle 6 1 10 17 2 (by decide) (by decide) m6_5) <|
  @step_up 6 1 10 18 (@triangle 6 1 10 18 1 (by decide) (by decide) m6_6) (@triangle 6 1 10 18 2 (by decide) (by decide) m6_7) <|
  @step_up 6 1 10 19 (@triangle 6 1 10 19 1 (by decide) (by decide) m6_8) (@triangle 6 1 10 19 2 (by decide) (by decide) m6_9) <|
  @step_up 6 1 10 20 (@triangle 6 1 10 20 1 (by decide) (by decide) m6_10) (@triangle 6 1 10 20 2 (by decide) (by decide) m6_11) <|
  @step_up 6 1 10 21 (@triangle 6 1 10 21 1 (by decide) (by decide) m6_12) (@triangle 6 1 10 21 2 (by decide) (by decide) m6_13) <|
  @step_up 6 1 10 22 (@triangle 6 1 10 22 1 (by decide) (by decide) m6_14) (@triangle 6 1 10 22 2 (by decide) (by decide) m6_15) <|
  @step_up 6 1 10 23 (@triangle 6 1 10 23 1 (by decide) (by decide) m6_16) (@triangle 6 1 10 23 2 (by decide) (by decide) m6_17) <|
  @step_up 6 1 10 24 (@triangle 6 1 10 24 1 (by decide) (by decide) m6_18) (@triangle 6 1 10 24 2 (by decide) (by decide) m6_19) <|
  @step_up 6 1 10 25 (@triangle 6 1 10 25 1 (by decide) (by decide) m6_20) (@triangle 6 1 10 25 2 (by decide) (by decide) m6_21) <|
  @step_up 6 1 10 26 (@triangle 6 1 10 26 1 (by decide) (by decide) m6_22) (@triangle 6 1 10 26 2 (by decide) (by decide) m6_23) <|
  @step_up 6 1 10 27 (@triangle 6 1 10 27 1 (by decide) (by decide) m6_24) (@triangle 6 1 10 27 2 (by decide) (by decide) m6_25) <|
  @step_up 6 1 10 28 (@triangle 6 1 10 28 1 (by decide) (by decide) m6_26) (@triangle 6 1 10 28 2 (by decide) (by decide) m6_27) <|
  @step_up 6 1 10 29 (@triangle 6 1 10 29 1 (by decide) (by decide) m6_28) (@triangle 6 1 10 29 2 (by decide) (by decide) m6_29) <|
  (@only_three 6 1 10 30 59 (by decide) (by decide) m6_499)
theorem edge6_10 : Tail 6 10 := strip (by decide) band6_10 edge6_11

theorem band6_9 : Above 6 1 9 13 :=
  @step_up 6 1 9 13 (@triangle 6 1 9 13 1 (by decide) (by decide) m6_330) (@triangle 6 1 9 13 2 (by decide) (by decide) m6_331) <|
  @step_up 6 1 9 14 (@triangle 6 1 9 14 1 (by decide) (by decide) m6_332) (@triangle 6 1 9 14 2 (by decide) (by decide) m6_333) <|
  @step_up 6 1 9 15 (@triangle 6 1 9 15 1 (by decide) (by decide) m6_334) (@triangle 6 1 9 15 2 (by decide) (by decide) m6_335) <|
  @step_up 6 1 9 16 (@triangle 6 1 9 16 1 (by decide) (by decide) m6_336) (@triangle 6 1 9 16 2 (by decide) (by decide) m6_337) <|
  @step_up 6 1 9 17 (@triangle 6 1 9 17 1 (by decide) (by decide) m6_338) (@triangle 6 1 9 17 2 (by decide) (by decide) m6_339) <|
  @step_up 6 1 9 18 (@triangle 6 1 9 18 1 (by decide) (by decide) m6_340) (@triangle 6 1 9 18 2 (by decide) (by decide) m6_341) <|
  @step_up 6 1 9 19 (@triangle 6 1 9 19 1 (by decide) (by decide) m6_342) (@triangle 6 1 9 19 2 (by decide) (by decide) m6_343) <|
  @step_up 6 1 9 20 (@triangle 6 1 9 20 1 (by decide) (by decide) m6_344) (@triangle 6 1 9 20 2 (by decide) (by decide) m6_345) <|
  @step_up 6 1 9 21 (@triangle 6 1 9 21 1 (by decide) (by decide) m6_346) (@triangle 6 1 9 21 2 (by decide) (by decide) m6_347) <|
  @step_up 6 1 9 22 (@triangle 6 1 9 22 1 (by decide) (by decide) m6_348) (@triangle 6 1 9 22 2 (by decide) (by decide) m6_349) <|
  @step_up 6 1 9 23 (@triangle 6 1 9 23 1 (by decide) (by decide) m6_350) (@triangle 6 1 9 23 2 (by decide) (by decide) m6_351) <|
  @step_up 6 1 9 24 (@triangle 6 1 9 24 1 (by decide) (by decide) m6_352) (@triangle 6 1 9 24 2 (by decide) (by decide) m6_353) <|
  @step_up 6 1 9 25 (@triangle 6 1 9 25 1 (by decide) (by decide) m6_354) (@triangle 6 1 9 25 2 (by decide) (by decide) m6_355) <|
  @step_up 6 1 9 26 (@triangle 6 1 9 26 1 (by decide) (by decide) m6_356) (@triangle 6 1 9 26 2 (by decide) (by decide) m6_357) <|
  (@only_three 6 1 9 27 53 (by decide) (by decide) m6_507)
theorem edge6_9 : Tail 6 9 := strip (by decide) band6_9 edge6_10

theorem band6_8 : Above 6 1 8 12 :=
  @step_up 6 1 8 12 (@triangle 6 1 8 12 1 (by decide) (by decide) m6_306) (@triangle 6 1 8 12 2 (by decide) (by decide) m6_307) <|
  @step_up 6 1 8 13 (@triangle 6 1 8 13 1 (by decide) (by decide) m6_308) (@triangle 6 1 8 13 2 (by decide) (by decide) m6_309) <|
  @step_up 6 1 8 14 (@triangle 6 1 8 14 1 (by decide) (by decide) m6_310) (@triangle 6 1 8 14 2 (by decide) (by decide) m6_311) <|
  @step_up 6 1 8 15 (@triangle 6 1 8 15 1 (by decide) (by decide) m6_312) (@triangle 6 1 8 15 2 (by decide) (by decide) m6_313) <|
  @step_up 6 1 8 16 (@triangle 6 1 8 16 1 (by decide) (by decide) m6_314) (@triangle 6 1 8 16 2 (by decide) (by decide) m6_315) <|
  @step_up 6 1 8 17 (@triangle 6 1 8 17 1 (by decide) (by decide) m6_316) (@triangle 6 1 8 17 2 (by decide) (by decide) m6_317) <|
  @step_up 6 1 8 18 (@triangle 6 1 8 18 1 (by decide) (by decide) m6_318) (@triangle 6 1 8 18 2 (by decide) (by decide) m6_319) <|
  @step_up 6 1 8 19 (@triangle 6 1 8 19 1 (by decide) (by decide) m6_320) (@triangle 6 1 8 19 2 (by decide) (by decide) m6_321) <|
  @step_up 6 1 8 20 (@triangle 6 1 8 20 1 (by decide) (by decide) m6_322) (@triangle 6 1 8 20 2 (by decide) (by decide) m6_323) <|
  @step_up 6 1 8 21 (@triangle 6 1 8 21 1 (by decide) (by decide) m6_324) (@triangle 6 1 8 21 2 (by decide) (by decide) m6_325) <|
  @step_up 6 1 8 22 (@triangle 6 1 8 22 1 (by decide) (by decide) m6_326) (@triangle 6 1 8 22 2 (by decide) (by decide) m6_327) <|
  @step_up 6 1 8 23 (@triangle 6 1 8 23 1 (by decide) (by decide) m6_328) (@triangle 6 1 8 23 2 (by decide) (by decide) m6_329) <|
  (@only_three 6 1 8 24 47 (by decide) (by decide) m6_506)
theorem edge6_8 : Tail 6 8 := strip (by decide) band6_8 edge6_9

theorem band6_7 : Above 6 1 7 10 :=
  @step_up 6 1 7 10 (@triangle 6 1 7 10 1 (by decide) (by decide) m6_284) (@triangle 6 1 7 10 2 (by decide) (by decide) m6_285) <|
  @step_up 6 1 7 11 (@triangle 6 1 7 11 1 (by decide) (by decide) m6_286) (@triangle 6 1 7 11 2 (by decide) (by decide) m6_287) <|
  @step_up 6 1 7 12 (@triangle 6 1 7 12 1 (by decide) (by decide) m6_288) (@triangle 6 1 7 12 2 (by decide) (by decide) m6_289) <|
  @step_up 6 1 7 13 (@triangle 6 1 7 13 1 (by decide) (by decide) m6_290) (@triangle 6 1 7 13 2 (by decide) (by decide) m6_291) <|
  @step_up 6 1 7 14 (@triangle 6 1 7 14 1 (by decide) (by decide) m6_292) (@triangle 6 1 7 14 2 (by decide) (by decide) m6_293) <|
  @step_up 6 1 7 15 (@triangle 6 1 7 15 1 (by decide) (by decide) m6_294) (@triangle 6 1 7 15 2 (by decide) (by decide) m6_295) <|
  @step_up 6 1 7 16 (@triangle 6 1 7 16 1 (by decide) (by decide) m6_296) (@triangle 6 1 7 16 2 (by decide) (by decide) m6_297) <|
  @step_up 6 1 7 17 (@triangle 6 1 7 17 1 (by decide) (by decide) m6_298) (@triangle 6 1 7 17 2 (by decide) (by decide) m6_299) <|
  @step_up 6 1 7 18 (@triangle 6 1 7 18 1 (by decide) (by decide) m6_300) (@triangle 6 1 7 18 2 (by decide) (by decide) m6_301) <|
  @step_up 6 1 7 19 (@triangle 6 1 7 19 1 (by decide) (by decide) m6_302) (@triangle 6 1 7 19 2 (by decide) (by decide) m6_303) <|
  @step_up 6 1 7 20 (@triangle 6 1 7 20 1 (by decide) (by decide) m6_304) (@triangle 6 1 7 20 2 (by decide) (by decide) m6_305) <|
  (@only_three 6 1 7 21 41 (by decide) (by decide) m6_505)
theorem edge6_7 : Tail 6 7 := strip (by decide) band6_7 edge6_8

theorem band6_6 : Above 6 1 6 9 :=
  @step_up 6 1 6 9 (@triangle 6 1 6 9 1 (by decide) (by decide) m6_282) (@triangle 6 1 6 9 2 (by decide) (by decide) m6_283) <|
  @step_up 6 1 6 10 (@triangle 6 1 6 10 1 (by decide) (by decide) m6_267) (@triangle 6 1 6 10 2 (by decide) (by decide) m6_268) <|
  @step_up 6 1 6 11 (@split_one 6 1 6 11 (@triangle 6 2 12 22 1 (by decide) (by decide) m6_376) (@triangle 6 2 13 23 1 (by decide) (by decide) m6_379) (@triangle 6 2 12 23 1 (by decide) (by decide) m6_377) (@triangle 6 2 12 23 2 (by decide) (by decide) m6_378)) (@triangle 6 1 6 11 2 (by decide) (by decide) m6_269) <|
  @step_up 6 1 6 12 (@triangle 6 1 6 12 1 (by decide) (by decide) m6_270) (@triangle 6 1 6 12 2 (by decide) (by decide) m6_271) <|
  @step_up 6 1 6 13 (@triangle 6 1 6 13 1 (by decide) (by decide) m6_272) (@triangle 6 1 6 13 2 (by decide) (by decide) m6_273) <|
  @step_up 6 1 6 14 (@triangle 6 1 6 14 1 (by decide) (by decide) m6_274) (@triangle 6 1 6 14 2 (by decide) (by decide) m6_275) <|
  @step_up 6 1 6 15 (@triangle 6 1 6 15 1 (by decide) (by decide) m6_276) (@triangle 6 1 6 15 2 (by decide) (by decide) m6_277) <|
  @step_up 6 1 6 16 (@triangle 6 1 6 16 1 (by decide) (by decide) m6_278) (@triangle 6 1 6 16 2 (by decide) (by decide) m6_279) <|
  @step_up 6 1 6 17 (@triangle 6 1 6 17 1 (by decide) (by decide) m6_280) (@triangle 6 1 6 17 2 (by decide) (by decide) m6_281) <|
  (@only_three 6 1 6 18 35 (by decide) (by decide) m6_504)
theorem edge6_6 : Tail 6 6 := strip (by decide) band6_6 edge6_7

theorem band6_5 : Above 6 1 5 7 :=
  @step_up 6 1 5 7 (@split_one 6 1 5 7 (@low_out 6 2 10 14 1 (by decide) (by decide)) (@low_out 6 2 11 15 1 (by decide) (by decide)) (@triangle 6 2 10 15 1 (by decide) (by decide) m6_358) (@triangle 6 2 10 15 2 (by decide) (by decide) m6_359)) (@triangle 6 1 5 7 2 (by decide) (by decide) m6_263) <|
  @step_up 6 1 5 8 (@split_one 6 1 5 8 (@triangle 6 2 10 16 1 (by decide) (by decide) m6_360) (@triangle 6 2 11 17 1 (by decide) (by decide) m6_370) (@triangle 6 2 10 17 1 (by decide) (by decide) m6_361) (@triangle 6 2 10 17 2 (by decide) (by decide) m6_362)) (@triangle 6 1 5 8 2 (by decide) (by decide) m6_264) <|
  @step_up 6 1 5 9 (@triangle 6 1 5 9 1 (by decide) (by decide) m6_265) (@triangle 6 1 5 9 2 (by decide) (by decide) m6_266) <|
  @step_up 6 1 5 10 (@split_one 6 1 5 10 (@triangle 6 2 10 20 1 (by decide) (by decide) m6_363) (@triangle 6 2 11 21 1 (by decide) (by decide) m6_371) (@triangle 6 2 10 21 1 (by decide) (by decide) m6_364) (@triangle 6 2 10 21 2 (by decide) (by decide) m6_365)) (@triangle 6 1 5 10 2 (by decide) (by decide) m6_256) <|
  @step_up 6 1 5 11 (@split_one 6 1 5 11 (@triangle 6 2 10 22 1 (by decide) (by decide) m6_366) (@triangle 6 2 11 23 1 (by decide) (by decide) m6_374) (@triangle 6 2 10 23 1 (by decide) (by decide) m6_368) (@triangle 6 2 10 23 2 (by decide) (by decide) m6_369)) (@split_two 6 1 5 11 (@triangle 6 2 10 22 2 (by decide) (by decide) m6_367) (@triangle 6 2 11 23 2 (by decide) (by decide) m6_375) (@triangle 6 2 11 22 1 (by decide) (by decide) m6_372) (@triangle 6 2 11 22 2 (by decide) (by decide) m6_373)) <|
  @step_up 6 1 5 12 (@triangle 6 1 5 12 1 (by decide) (by decide) m6_257) (@triangle 6 1 5 12 2 (by decide) (by decide) m6_258) <|
  @step_up 6 1 5 13 (@triangle 6 1 5 13 1 (by decide) (by decide) m6_259) (@triangle 6 1 5 13 2 (by decide) (by decide) m6_260) <|
  @step_up 6 1 5 14 (@triangle 6 1 5 14 1 (by decide) (by decide) m6_261) (@triangle 6 1 5 14 2 (by decide) (by decide) m6_262) <|
  (@only_three 6 1 5 15 29 (by decide) (by decide) m6_503)
theorem edge6_5 : Tail 6 5 := strip (by decide) band6_5 edge6_6

theorem band6_4 : Above 6 1 4 6 :=
  @step_up 6 1 4 6 (@split_one 6 1 4 6 (@triangle 6 2 8 12 1 (by decide) (by decide) m6_456) (@triangle 6 2 9 13 1 (by decide) (by decide) m6_471) (@triangle 6 2 8 13 1 (by decide) (by decide) m6_457) (@triangle 6 2 8 13 2 (by decide) (by decide) m6_458)) (@triangle 6 1 4 6 2 (by decide) (by decide) m6_253) <|
  @step_up 6 1 4 7 (@split_one 6 1 4 7 (@triangle 6 2 8 14 1 (by decide) (by decide) m6_459) (@triangle 6 2 9 15 1 (by decide) (by decide) m6_474) (@triangle 6 2 8 15 1 (by decide) (by decide) m6_461) (@triangle 6 2 8 15 2 (by decide) (by decide) m6_462)) (@split_two 6 1 4 7 (@triangle 6 2 8 14 2 (by decide) (by decide) m6_460) (@triangle 6 2 9 15 2 (by decide) (by decide) m6_475) (@triangle 6 2 9 14 1 (by decide) (by decide) m6_472) (@triangle 6 2 9 14 2 (by decide) (by decide) m6_473)) <|
  @step_up 6 1 4 8 (@split_one 6 1 4 8 (@triangle 6 2 8 16 1 (by decide) (by decide) m6_463) (@triangle 6 2 9 17 1 (by decide) (by decide) m6_478) (@triangle 6 2 8 17 1 (by decide) (by decide) m6_465) (@triangle 6 2 8 17 2 (by decide) (by decide) m6_466)) (@split_two 6 1 4 8 (@triangle 6 2 8 16 2 (by decide) (by decide) m6_464) (@triangle 6 2 9 17 2 (by decide) (by decide) m6_479) (@triangle 6 2 9 16 1 (by decide) (by decide) m6_476) (@triangle 6 2 9 16 2 (by decide) (by decide) m6_477)) <|
  @step_up 6 1 4 9 (@triangle 6 1 4 9 1 (by decide) (by decide) m6_254) (@triangle 6 1 4 9 2 (by decide) (by decide) m6_255) <|
  @step_up 6 1 4 10 (@triangle 6 1 4 10 1 (by decide) (by decide) m6_243) (@triangle 6 1 4 10 2 (by decide) (by decide) m6_244) <|
  @step_up 6 1 4 11 (@split_one 6 1 4 11 (@triangle 6 2 8 22 1 (by decide) (by decide) m6_467) (@triangle 6 2 9 23 1 (by decide) (by decide) m6_482) (@triangle 6 2 8 23 1 (by decide) (by decide) m6_469) (@triangle 6 2 8 23 2 (by decide) (by decide) m6_470)) (@split_two 6 1 4 11 (@triangle 6 2 8 22 2 (by decide) (by decide) m6_468) (@triangle 6 2 9 23 2 (by decide) (by decide) m6_483) (@triangle 6 2 9 22 1 (by decide) (by decide) m6_480) (@triangle 6 2 9 22 2 (by decide) (by decide) m6_481)) <|
  @step_up 6 1 4 12 (@triangle 6 1 4 12 1 (by decide) (by decide) m6_245) (@triangle 6 1 4 12 2 (by decide) (by decide) m6_246) <|
  @step_up 6 1 4 13 (@triangle 6 1 4 13 1 (by decide) (by decide) m6_247) (@triangle 6 1 4 13 2 (by decide) (by decide) m6_248) <|
  @step_up 6 1 4 14 (@triangle 6 1 4 14 1 (by decide) (by decide) m6_249) (@triangle 6 1 4 14 2 (by decide) (by decide) m6_250) <|
  @step_up 6 1 4 15 (@triangle 6 1 4 15 1 (by decide) (by decide) m6_251) (@triangle 6 1 4 15 2 (by decide) (by decide) m6_252) <|
  (@only_three 6 1 4 16 31 (by decide) (by decide) m6_502)
theorem edge6_4 : Tail 6 4 := strip (by decide) band6_4 edge6_5

theorem band6_3 : Above 6 1 3 4 :=
  @step_up 6 1 3 4 (@split_one 6 1 3 4 (@low_out 6 2 6 8 1 (by decide) (by decide)) (@low_out 6 2 7 9 1 (by decide) (by decide)) (@triangle 6 2 6 9 1 (by decide) (by decide) m6_438) (@triangle 6 2 6 9 2 (by decide) (by decide) m6_439)) (@triangle 6 1 3 4 2 (by decide) (by decide) m6_240) <|
  @step_up 6 1 3 5 (@split_one 6 1 3 5 (@triangle 6 2 6 10 1 (by decide) (by decide) m6_422) (@triangle 6 2 7 11 1 (by decide) (by decide) m6_442) (@triangle 6 2 6 11 1 (by decide) (by decide) m6_424) (@triangle 6 2 6 11 2 (by decide) (by decide) m6_425)) (@split_two 6 1 3 5 (@triangle 6 2 6 10 2 (by decide) (by decide) m6_423) (@triangle 6 2 7 11 2 (by decide) (by decide) m6_443) (@triangle 6 2 7 10 1 (by decide) (by decide) m6_440) (@triangle 6 2 7 10 2 (by decide) (by decide) m6_441)) <|
  @step_up 6 1 3 6 (@split_one 6 1 3 6 (@triangle 6 2 6 12 1 (by decide) (by decide) m6_426) (@triangle 6 2 7 13 1 (by decide) (by decide) m6_446) (@triangle 6 2 6 13 1 (by decide) (by decide) m6_428) (@triangle 6 2 6 13 2 (by decide) (by decide) m6_429)) (@split_two 6 1 3 6 (@triangle 6 2 6 12 2 (by decide) (by decide) m6_427) (@triangle 6 2 7 13 2 (by decide) (by decide) m6_447) (@triangle 6 2 7 12 1 (by decide) (by decide) m6_444) (@triangle 6 2 7 12 2 (by decide) (by decide) m6_445)) <|
  @step_up 6 1 3 7 (@split_one 6 1 3 7 (@triangle 6 2 6 14 1 (by decide) (by decide) m6_430) (@triangle 6 2 7 15 1 (by decide) (by decide) m6_450) (@triangle 6 2 6 15 1 (by decide) (by decide) m6_432) (@triangle 6 2 6 15 2 (by decide) (by decide) m6_433)) (@split_two 6 1 3 7 (@triangle 6 2 6 14 2 (by decide) (by decide) m6_431) (@triangle 6 2 7 15 2 (by decide) (by decide) m6_451) (@triangle 6 2 7 14 1 (by decide) (by decide) m6_448) (@triangle 6 2 7 14 2 (by decide) (by decide) m6_449)) <|
  @step_up 6 1 3 8 (@split_one 6 1 3 8 (@triangle 6 2 6 16 1 (by decide) (by decide) m6_434) (@triangle 6 2 7 17 1 (by decide) (by decide) m6_454) (@triangle 6 2 6 17 1 (by decide) (by decide) m6_436) (@triangle 6 2 6 17 2 (by decide) (by decide) m6_437)) (@split_two 6 1 3 8 (@triangle 6 2 6 16 2 (by decide) (by decide) m6_435) (@triangle 6 2 7 17 2 (by decide) (by decide) m6_455) (@triangle 6 2 7 16 1 (by decide) (by decide) m6_452) (@triangle 6 2 7 16 2 (by decide) (by decide) m6_453)) <|
  @step_up 6 1 3 9 (@triangle 6 1 3 9 1 (by decide) (by decide) m6_241) (@triangle 6 1 3 9 2 (by decide) (by decide) m6_242) <|
  @step_up 6 1 3 10 (@triangle 6 1 3 10 1 (by decide) (by decide) m6_236) (@triangle 6 1 3 10 2 (by decide) (by decide) m6_237) <|
  @step_up 6 1 3 11 (@triangle 6 1 3 11 1 (by decide) (by decide) m6_238) (@triangle 6 1 3 11 2 (by decide) (by decide) m6_239) <|
  (@only_three 6 1 3 12 23 (by decide) (by decide) m6_501)
theorem edge6_3 : Tail 6 3 := strip (by decide) band6_3 edge6_4

theorem band6_2 : Above 6 1 2 3 :=
  @step_up 6 1 2 3 (@split_one 6 1 2 3 (@triangle 6 2 4 6 1 (by decide) (by decide) m6_403) (@triangle 6 2 5 7 1 (by decide) (by decide) m6_417) (@triangle 6 2 4 7 1 (by decide) (by decide) m6_405) (@triangle 6 2 4 7 2 (by decide) (by decide) m6_406)) (@split_two 6 1 2 3 (@triangle 6 2 4 6 2 (by decide) (by decide) m6_404) (@triangle 6 2 5 7 2 (by decide) (by decide) m6_418) (@low_out 6 2 5 6 1 (by decide) (by decide)) (@low_out 6 2 5 6 2 (by decide) (by decide))) <|
  @step_up 6 1 2 4 (@split_one 6 1 2 4 (@split_one 6 2 4 8 (@triangle 6 4 8 16 1 (by decide) (by decide) m6_490) (@triangle 6 4 9 17 1 (by decide) (by decide) m6_496) (@triangle 6 4 8 17 1 (by decide) (by decide) m6_492) (@triangle 6 4 8 17 2 (by decide) (by decide) m6_493)) (@triangle 6 2 5 9 1 (by decide) (by decide) m6_420) (@triangle 6 2 4 9 1 (by decide) (by decide) m6_407) (@triangle 6 2 4 9 2 (by decide) (by decide) m6_408)) (@split_two 6 1 2 4 (@split_two 6 2 4 8 (@triangle 6 4 8 16 2 (by decide) (by decide) m6_491) (@triangle 6 4 9 17 2 (by decide) (by decide) m6_497) (@triangle 6 4 9 16 1 (by decide) (by decide) m6_494) (@triangle 6 4 9 16 2 (by decide) (by decide) m6_495)) (@triangle 6 2 5 9 2 (by decide) (by decide) m6_421) (@split_one 6 2 5 8 (@triangle 6 4 10 16 1 (by decide) (by decide) m6_484) (@triangle 6 4 11 17 1 (by decide) (by decide) m6_487) (@triangle 6 4 10 17 1 (by decide) (by decide) m6_485) (@triangle 6 4 10 17 2 (by decide) (by decide) m6_486)) (@triangle 6 2 5 8 2 (by decide) (by decide) m6_419)) <|
  @step_up 6 1 2 5 (@split_one 6 1 2 5 (@triangle 6 2 4 10 1 (by decide) (by decide) m6_395) (@triangle 6 2 5 11 1 (by decide) (by decide) m6_411) (@triangle 6 2 4 11 1 (by decide) (by decide) m6_397) (@triangle 6 2 4 11 2 (by decide) (by decide) m6_398)) (@split_two 6 1 2 5 (@triangle 6 2 4 10 2 (by decide) (by decide) m6_396) (@triangle 6 2 5 11 2 (by decide) (by decide) m6_412) (@triangle 6 2 5 10 1 (by decide) (by decide) m6_409) (@triangle 6 2 5 10 2 (by decide) (by decide) m6_410)) <|
  @step_up 6 1 2 6 (@split_one 6 1 2 6 (@triangle 6 2 4 12 1 (by decide) (by decide) m6_399) (@triangle 6 2 5 13 1 (by decide) (by decide) m6_415) (@triangle 6 2 4 13 1 (by decide) (by decide) m6_401) (@triangle 6 2 4 13 2 (by decide) (by decide) m6_402)) (@split_two 6 1 2 6 (@triangle 6 2 4 12 2 (by decide) (by decide) m6_400) (@triangle 6 2 5 13 2 (by decide) (by decide) m6_416) (@triangle 6 2 5 12 1 (by decide) (by decide) m6_413) (@triangle 6 2 5 12 2 (by decide) (by decide) m6_414)) <|
  @step_up 6 1 2 7 (@triangle 6 1 2 7 1 (by decide) (by decide) m6_234) (@triangle 6 1 2 7 2 (by decide) (by decide) m6_235) <|
  (@only_three 6 1 2 8 15 (by decide) (by decide) m6_500)
theorem edge6_2 : Tail 6 2 := strip (by decide) band6_2 edge6_3

theorem band6_1 : Above 6 1 1 1 :=
  @step_up 6 1 1 1 (@split_one 6 1 1 1 (@low_out 6 2 2 2 1 (by decide) (by decide)) (@low_out 6 2 3 3 1 (by decide) (by decide)) (@triangle 6 2 2 3 1 (by decide) (by decide) m6_380) (@split_two 6 2 2 3 (@triangle 6 4 4 6 2 (by decide) (by decide) m6_488) (@triangle 6 4 5 7 2 (by decide) (by decide) m6_489) (@low_out 6 4 5 6 1 (by decide) (by decide)) (@low_out 6 4 5 6 2 (by decide) (by decide)))) (@split_two 6 1 1 1 (@low_out 6 2 2 2 2 (by decide) (by decide)) (@low_out 6 2 3 3 2 (by decide) (by decide)) (@low_out 6 2 3 2 1 (by decide) (by decide)) (@low_out 6 2 3 2 2 (by decide) (by decide))) <|
  @step_up 6 1 1 2 (@split_one 6 1 1 2 (@triangle 6 2 2 4 1 (by decide) (by decide) m6_381) (@triangle 6 2 3 5 1 (by decide) (by decide) m6_387) (@triangle 6 2 2 5 1 (by decide) (by decide) m6_383) (@triangle 6 2 2 5 2 (by decide) (by decide) m6_384)) (@split_two 6 1 1 2 (@triangle 6 2 2 4 2 (by decide) (by decide) m6_382) (@triangle 6 2 3 5 2 (by decide) (by decide) m6_388) (@triangle 6 2 3 4 1 (by decide) (by decide) m6_385) (@triangle 6 2 3 4 2 (by decide) (by decide) m6_386)) <|
  @step_up 6 1 1 3 (@split_one 6 1 1 3 (Above.triangle (@only_three 6 2 2 6 11 (by decide) (by decide) m6_508)) (@triangle 6 2 3 7 1 (by decide) (by decide) m6_391) (Above.triangle (@only_three 6 2 2 7 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 7 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 3 (Above.triangle (@only_three 6 2 2 6 11 (by decide) (by decide) m6_508)) (@triangle 6 2 3 7 2 (by decide) (by decide) m6_392) (@triangle 6 2 3 6 1 (by decide) (by decide) m6_389) (@triangle 6 2 3 6 2 (by decide) (by decide) m6_390)) <|
  @step_up 6 1 1 4 (@split_one 6 1 1 4 (Above.triangle (@only_three 6 2 2 8 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 9 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 9 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 9 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 4 (Above.triangle (@only_three 6 2 2 8 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 9 17 (by decide) (by decide) m6_509)) (@triangle 6 2 3 8 1 (by decide) (by decide) m6_393) (@triangle 6 2 3 8 2 (by decide) (by decide) m6_394)) <|
  @step_up 6 1 1 5 (@split_one 6 1 1 5 (Above.triangle (@only_three 6 2 2 10 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 11 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 11 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 11 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 5 (Above.triangle (@only_three 6 2 2 10 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 11 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 10 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 10 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 6 (@split_one 6 1 1 6 (Above.triangle (@only_three 6 2 2 12 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 13 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 13 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 13 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 6 (Above.triangle (@only_three 6 2 2 12 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 13 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 12 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 12 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 7 (@split_one 6 1 1 7 (Above.triangle (@only_three 6 2 2 14 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 15 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 15 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 15 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 7 (Above.triangle (@only_three 6 2 2 14 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 15 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 14 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 14 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 8 (@split_one 6 1 1 8 (Above.triangle (@only_three 6 2 2 16 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 17 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 17 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 17 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 8 (Above.triangle (@only_three 6 2 2 16 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 17 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 16 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 16 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 9 (@split_one 6 1 1 9 (Above.triangle (@only_three 6 2 2 18 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 19 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 19 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 19 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 9 (Above.triangle (@only_three 6 2 2 18 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 19 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 18 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 18 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 10 (@split_one 6 1 1 10 (Above.triangle (@only_three 6 2 2 20 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 21 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 21 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 21 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 10 (Above.triangle (@only_three 6 2 2 20 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 21 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 20 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 20 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 11 (@split_one 6 1 1 11 (Above.triangle (@only_three 6 2 2 22 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 23 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 23 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 23 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 11 (Above.triangle (@only_three 6 2 2 22 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 23 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 22 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 22 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 12 (@split_one 6 1 1 12 (Above.triangle (@only_three 6 2 2 24 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 25 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 25 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 25 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 12 (Above.triangle (@only_three 6 2 2 24 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 25 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 24 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 24 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 13 (@split_one 6 1 1 13 (Above.triangle (@only_three 6 2 2 26 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 27 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 27 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 27 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 13 (Above.triangle (@only_three 6 2 2 26 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 27 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 26 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 26 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 14 (@split_one 6 1 1 14 (Above.triangle (@only_three 6 2 2 28 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 29 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 29 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 29 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 14 (Above.triangle (@only_three 6 2 2 28 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 29 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 28 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 28 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 15 (@split_one 6 1 1 15 (Above.triangle (@only_three 6 2 2 30 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 31 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 31 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 31 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 15 (Above.triangle (@only_three 6 2 2 30 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 31 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 30 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 30 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 16 (@split_one 6 1 1 16 (Above.triangle (@only_three 6 2 2 32 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 33 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 33 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 33 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 16 (Above.triangle (@only_three 6 2 2 32 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 33 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 32 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 32 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 17 (@split_one 6 1 1 17 (Above.triangle (@only_three 6 2 2 34 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 35 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 35 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 35 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 17 (Above.triangle (@only_three 6 2 2 34 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 35 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 34 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 34 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 18 (@split_one 6 1 1 18 (Above.triangle (@only_three 6 2 2 36 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 37 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 37 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 37 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 18 (Above.triangle (@only_three 6 2 2 36 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 37 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 36 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 36 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 19 (@split_one 6 1 1 19 (Above.triangle (@only_three 6 2 2 38 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 39 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 39 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 39 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 19 (Above.triangle (@only_three 6 2 2 38 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 39 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 38 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 38 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 20 (@split_one 6 1 1 20 (Above.triangle (@only_three 6 2 2 40 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 41 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 41 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 41 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 20 (Above.triangle (@only_three 6 2 2 40 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 41 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 40 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 40 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 21 (@split_one 6 1 1 21 (Above.triangle (@only_three 6 2 2 42 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 43 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 43 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 43 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 21 (Above.triangle (@only_three 6 2 2 42 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 43 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 42 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 42 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 22 (@split_one 6 1 1 22 (Above.triangle (@only_three 6 2 2 44 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 45 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 45 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 45 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 22 (Above.triangle (@only_three 6 2 2 44 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 45 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 44 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 44 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 23 (@split_one 6 1 1 23 (Above.triangle (@only_three 6 2 2 46 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 47 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 47 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 47 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 23 (Above.triangle (@only_three 6 2 2 46 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 47 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 46 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 46 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 24 (@split_one 6 1 1 24 (Above.triangle (@only_three 6 2 2 48 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 49 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 49 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 49 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 24 (Above.triangle (@only_three 6 2 2 48 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 49 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 48 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 48 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 25 (@split_one 6 1 1 25 (Above.triangle (@only_three 6 2 2 50 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 51 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 51 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 51 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 25 (Above.triangle (@only_three 6 2 2 50 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 51 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 50 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 50 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 26 (@split_one 6 1 1 26 (Above.triangle (@only_three 6 2 2 52 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 53 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 53 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 53 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 26 (Above.triangle (@only_three 6 2 2 52 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 53 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 52 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 52 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 27 (@split_one 6 1 1 27 (Above.triangle (@only_three 6 2 2 54 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 55 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 55 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 55 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 27 (Above.triangle (@only_three 6 2 2 54 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 55 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 54 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 54 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 28 (@split_one 6 1 1 28 (Above.triangle (@only_three 6 2 2 56 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 57 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 57 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 57 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 28 (Above.triangle (@only_three 6 2 2 56 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 57 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 56 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 56 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 29 (@split_one 6 1 1 29 (Above.triangle (@only_three 6 2 2 58 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 59 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 59 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 59 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 29 (Above.triangle (@only_three 6 2 2 58 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 59 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 58 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 58 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 30 (@split_one 6 1 1 30 (Above.triangle (@only_three 6 2 2 60 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 61 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 61 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 61 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 30 (Above.triangle (@only_three 6 2 2 60 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 61 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 60 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 60 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 31 (@split_one 6 1 1 31 (Above.triangle (@only_three 6 2 2 62 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 63 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 63 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 63 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 31 (Above.triangle (@only_three 6 2 2 62 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 63 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 62 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 62 17 (by decide) (by decide) m6_509))) <|
  @step_up 6 1 1 32 (@split_one 6 1 1 32 (Above.triangle (@only_three 6 2 2 64 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 65 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 2 65 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 2 65 11 (by decide) (by decide) m6_508))) (@split_two 6 1 1 32 (Above.triangle (@only_three 6 2 2 64 11 (by decide) (by decide) m6_508)) (Above.triangle (@only_three 6 2 3 65 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 64 17 (by decide) (by decide) m6_509)) (Above.triangle (@only_three 6 2 3 64 17 (by decide) (by decide) m6_509))) <|
  (@high_out 6 1 1 33 (by decide) (by decide))
theorem edge6_1 : Tail 6 1 := strip (by decide) band6_1 edge6_2

end Whitney.Maximum
