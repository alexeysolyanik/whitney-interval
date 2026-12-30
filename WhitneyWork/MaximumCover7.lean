import WhitneyLean
import WhitneyWork.MaximumCover
import WhitneyWork.MaximumN7B0
import WhitneyWork.MaximumN7B1
import WhitneyWork.MaximumN7B2
import WhitneyWork.MaximumN7B3
import WhitneyWork.MaximumN7B4
import WhitneyWork.MaximumN7B5
import WhitneyWork.MaximumN7B6
import WhitneyWork.MaximumN7B7
import WhitneyWork.MaximumN7B8
import WhitneyWork.MaximumN7B9
import WhitneyWork.MaximumN7B10

namespace Whitney.Maximum
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.style.longLine false
theorem edge7_23 : Tail 7 23 := end_strip (by decide)

theorem band7_22 : Above 7 1 22 33 :=
  @step_up 7 1 22 33 (@triangle 7 1 22 33 1 (by decide) (by decide) m7_254) (@triangle 7 1 22 33 2 (by decide) (by decide) m7_255) <|
  (@high_out 7 1 22 34 (by decide) (by decide))
theorem edge7_22 : Tail 7 22 := strip (by decide) band7_22 edge7_23

theorem band7_21 : Above 7 1 21 31 :=
  @step_up 7 1 21 31 (@triangle 7 1 21 31 1 (by decide) (by decide) m7_248) (@triangle 7 1 21 31 2 (by decide) (by decide) m7_249) <|
  @step_up 7 1 21 32 (@triangle 7 1 21 32 1 (by decide) (by decide) m7_250) (@triangle 7 1 21 32 2 (by decide) (by decide) m7_251) <|
  @step_up 7 1 21 33 (@triangle 7 1 21 33 1 (by decide) (by decide) m7_252) (@triangle 7 1 21 33 2 (by decide) (by decide) m7_253) <|
  (@high_out 7 1 21 34 (by decide) (by decide))
theorem edge7_21 : Tail 7 21 := strip (by decide) band7_21 edge7_22

theorem band7_20 : Above 7 1 20 30 :=
  @step_up 7 1 20 30 (@triangle 7 1 20 30 1 (by decide) (by decide) m7_240) (@triangle 7 1 20 30 2 (by decide) (by decide) m7_241) <|
  @step_up 7 1 20 31 (@triangle 7 1 20 31 1 (by decide) (by decide) m7_242) (@triangle 7 1 20 31 2 (by decide) (by decide) m7_243) <|
  @step_up 7 1 20 32 (@triangle 7 1 20 32 1 (by decide) (by decide) m7_244) (@triangle 7 1 20 32 2 (by decide) (by decide) m7_245) <|
  @step_up 7 1 20 33 (@triangle 7 1 20 33 1 (by decide) (by decide) m7_246) (@triangle 7 1 20 33 2 (by decide) (by decide) m7_247) <|
  (@high_out 7 1 20 34 (by decide) (by decide))
theorem edge7_20 : Tail 7 20 := strip (by decide) band7_20 edge7_21

theorem band7_19 : Above 7 1 19 28 :=
  @step_up 7 1 19 28 (@triangle 7 1 19 28 1 (by decide) (by decide) m7_228) (@triangle 7 1 19 28 2 (by decide) (by decide) m7_229) <|
  @step_up 7 1 19 29 (@triangle 7 1 19 29 1 (by decide) (by decide) m7_230) (@triangle 7 1 19 29 2 (by decide) (by decide) m7_231) <|
  @step_up 7 1 19 30 (@triangle 7 1 19 30 1 (by decide) (by decide) m7_232) (@triangle 7 1 19 30 2 (by decide) (by decide) m7_233) <|
  @step_up 7 1 19 31 (@triangle 7 1 19 31 1 (by decide) (by decide) m7_234) (@triangle 7 1 19 31 2 (by decide) (by decide) m7_235) <|
  @step_up 7 1 19 32 (@triangle 7 1 19 32 1 (by decide) (by decide) m7_236) (@triangle 7 1 19 32 2 (by decide) (by decide) m7_237) <|
  @step_up 7 1 19 33 (@triangle 7 1 19 33 1 (by decide) (by decide) m7_238) (@triangle 7 1 19 33 2 (by decide) (by decide) m7_239) <|
  (@high_out 7 1 19 34 (by decide) (by decide))
theorem edge7_19 : Tail 7 19 := strip (by decide) band7_19 edge7_20

theorem band7_18 : Above 7 1 18 27 :=
  @step_up 7 1 18 27 (@triangle 7 1 18 27 1 (by decide) (by decide) m7_214) (@triangle 7 1 18 27 2 (by decide) (by decide) m7_215) <|
  @step_up 7 1 18 28 (@triangle 7 1 18 28 1 (by decide) (by decide) m7_216) (@triangle 7 1 18 28 2 (by decide) (by decide) m7_217) <|
  @step_up 7 1 18 29 (@triangle 7 1 18 29 1 (by decide) (by decide) m7_218) (@triangle 7 1 18 29 2 (by decide) (by decide) m7_219) <|
  @step_up 7 1 18 30 (@triangle 7 1 18 30 1 (by decide) (by decide) m7_220) (@triangle 7 1 18 30 2 (by decide) (by decide) m7_221) <|
  @step_up 7 1 18 31 (@triangle 7 1 18 31 1 (by decide) (by decide) m7_222) (@triangle 7 1 18 31 2 (by decide) (by decide) m7_223) <|
  @step_up 7 1 18 32 (@triangle 7 1 18 32 1 (by decide) (by decide) m7_224) (@triangle 7 1 18 32 2 (by decide) (by decide) m7_225) <|
  @step_up 7 1 18 33 (@triangle 7 1 18 33 1 (by decide) (by decide) m7_226) (@triangle 7 1 18 33 2 (by decide) (by decide) m7_227) <|
  (@high_out 7 1 18 34 (by decide) (by decide))
theorem edge7_18 : Tail 7 18 := strip (by decide) band7_18 edge7_19

theorem band7_17 : Above 7 1 17 25 :=
  @step_up 7 1 17 25 (@triangle 7 1 17 25 1 (by decide) (by decide) m7_196) (@triangle 7 1 17 25 2 (by decide) (by decide) m7_197) <|
  @step_up 7 1 17 26 (@triangle 7 1 17 26 1 (by decide) (by decide) m7_198) (@triangle 7 1 17 26 2 (by decide) (by decide) m7_199) <|
  @step_up 7 1 17 27 (@triangle 7 1 17 27 1 (by decide) (by decide) m7_200) (@triangle 7 1 17 27 2 (by decide) (by decide) m7_201) <|
  @step_up 7 1 17 28 (@triangle 7 1 17 28 1 (by decide) (by decide) m7_202) (@triangle 7 1 17 28 2 (by decide) (by decide) m7_203) <|
  @step_up 7 1 17 29 (@triangle 7 1 17 29 1 (by decide) (by decide) m7_204) (@triangle 7 1 17 29 2 (by decide) (by decide) m7_205) <|
  @step_up 7 1 17 30 (@triangle 7 1 17 30 1 (by decide) (by decide) m7_206) (@triangle 7 1 17 30 2 (by decide) (by decide) m7_207) <|
  @step_up 7 1 17 31 (@triangle 7 1 17 31 1 (by decide) (by decide) m7_208) (@triangle 7 1 17 31 2 (by decide) (by decide) m7_209) <|
  @step_up 7 1 17 32 (@triangle 7 1 17 32 1 (by decide) (by decide) m7_210) (@triangle 7 1 17 32 2 (by decide) (by decide) m7_211) <|
  @step_up 7 1 17 33 (@triangle 7 1 17 33 1 (by decide) (by decide) m7_212) (@triangle 7 1 17 33 2 (by decide) (by decide) m7_213) <|
  (@high_out 7 1 17 34 (by decide) (by decide))
theorem edge7_17 : Tail 7 17 := strip (by decide) band7_17 edge7_18

theorem band7_16 : Above 7 1 16 24 :=
  @step_up 7 1 16 24 (@triangle 7 1 16 24 1 (by decide) (by decide) m7_176) (@triangle 7 1 16 24 2 (by decide) (by decide) m7_177) <|
  @step_up 7 1 16 25 (@triangle 7 1 16 25 1 (by decide) (by decide) m7_178) (@triangle 7 1 16 25 2 (by decide) (by decide) m7_179) <|
  @step_up 7 1 16 26 (@triangle 7 1 16 26 1 (by decide) (by decide) m7_180) (@triangle 7 1 16 26 2 (by decide) (by decide) m7_181) <|
  @step_up 7 1 16 27 (@triangle 7 1 16 27 1 (by decide) (by decide) m7_182) (@triangle 7 1 16 27 2 (by decide) (by decide) m7_183) <|
  @step_up 7 1 16 28 (@triangle 7 1 16 28 1 (by decide) (by decide) m7_184) (@triangle 7 1 16 28 2 (by decide) (by decide) m7_185) <|
  @step_up 7 1 16 29 (@triangle 7 1 16 29 1 (by decide) (by decide) m7_186) (@triangle 7 1 16 29 2 (by decide) (by decide) m7_187) <|
  @step_up 7 1 16 30 (@triangle 7 1 16 30 1 (by decide) (by decide) m7_188) (@triangle 7 1 16 30 2 (by decide) (by decide) m7_189) <|
  @step_up 7 1 16 31 (@triangle 7 1 16 31 1 (by decide) (by decide) m7_190) (@triangle 7 1 16 31 2 (by decide) (by decide) m7_191) <|
  @step_up 7 1 16 32 (@triangle 7 1 16 32 1 (by decide) (by decide) m7_192) (@triangle 7 1 16 32 2 (by decide) (by decide) m7_193) <|
  @step_up 7 1 16 33 (@triangle 7 1 16 33 1 (by decide) (by decide) m7_194) (@triangle 7 1 16 33 2 (by decide) (by decide) m7_195) <|
  (@high_out 7 1 16 34 (by decide) (by decide))
theorem edge7_16 : Tail 7 16 := strip (by decide) band7_16 edge7_17

theorem band7_15 : Above 7 1 15 22 :=
  @step_up 7 1 15 22 (@triangle 7 1 15 22 1 (by decide) (by decide) m7_152) (@triangle 7 1 15 22 2 (by decide) (by decide) m7_153) <|
  @step_up 7 1 15 23 (@triangle 7 1 15 23 1 (by decide) (by decide) m7_154) (@triangle 7 1 15 23 2 (by decide) (by decide) m7_155) <|
  @step_up 7 1 15 24 (@triangle 7 1 15 24 1 (by decide) (by decide) m7_156) (@triangle 7 1 15 24 2 (by decide) (by decide) m7_157) <|
  @step_up 7 1 15 25 (@triangle 7 1 15 25 1 (by decide) (by decide) m7_158) (@triangle 7 1 15 25 2 (by decide) (by decide) m7_159) <|
  @step_up 7 1 15 26 (@triangle 7 1 15 26 1 (by decide) (by decide) m7_160) (@triangle 7 1 15 26 2 (by decide) (by decide) m7_161) <|
  @step_up 7 1 15 27 (@triangle 7 1 15 27 1 (by decide) (by decide) m7_162) (@triangle 7 1 15 27 2 (by decide) (by decide) m7_163) <|
  @step_up 7 1 15 28 (@triangle 7 1 15 28 1 (by decide) (by decide) m7_164) (@triangle 7 1 15 28 2 (by decide) (by decide) m7_165) <|
  @step_up 7 1 15 29 (@triangle 7 1 15 29 1 (by decide) (by decide) m7_166) (@triangle 7 1 15 29 2 (by decide) (by decide) m7_167) <|
  @step_up 7 1 15 30 (@triangle 7 1 15 30 1 (by decide) (by decide) m7_168) (@triangle 7 1 15 30 2 (by decide) (by decide) m7_169) <|
  @step_up 7 1 15 31 (@triangle 7 1 15 31 1 (by decide) (by decide) m7_170) (@triangle 7 1 15 31 2 (by decide) (by decide) m7_171) <|
  @step_up 7 1 15 32 (@triangle 7 1 15 32 1 (by decide) (by decide) m7_172) (@triangle 7 1 15 32 2 (by decide) (by decide) m7_173) <|
  @step_up 7 1 15 33 (@triangle 7 1 15 33 1 (by decide) (by decide) m7_174) (@triangle 7 1 15 33 2 (by decide) (by decide) m7_175) <|
  (@high_out 7 1 15 34 (by decide) (by decide))
theorem edge7_15 : Tail 7 15 := strip (by decide) band7_15 edge7_16

theorem band7_14 : Above 7 1 14 21 :=
  @step_up 7 1 14 21 (@triangle 7 1 14 21 1 (by decide) (by decide) m7_126) (@triangle 7 1 14 21 2 (by decide) (by decide) m7_127) <|
  @step_up 7 1 14 22 (@triangle 7 1 14 22 1 (by decide) (by decide) m7_128) (@triangle 7 1 14 22 2 (by decide) (by decide) m7_129) <|
  @step_up 7 1 14 23 (@triangle 7 1 14 23 1 (by decide) (by decide) m7_130) (@triangle 7 1 14 23 2 (by decide) (by decide) m7_131) <|
  @step_up 7 1 14 24 (@triangle 7 1 14 24 1 (by decide) (by decide) m7_132) (@triangle 7 1 14 24 2 (by decide) (by decide) m7_133) <|
  @step_up 7 1 14 25 (@triangle 7 1 14 25 1 (by decide) (by decide) m7_134) (@triangle 7 1 14 25 2 (by decide) (by decide) m7_135) <|
  @step_up 7 1 14 26 (@triangle 7 1 14 26 1 (by decide) (by decide) m7_136) (@triangle 7 1 14 26 2 (by decide) (by decide) m7_137) <|
  @step_up 7 1 14 27 (@triangle 7 1 14 27 1 (by decide) (by decide) m7_138) (@triangle 7 1 14 27 2 (by decide) (by decide) m7_139) <|
  @step_up 7 1 14 28 (@triangle 7 1 14 28 1 (by decide) (by decide) m7_140) (@triangle 7 1 14 28 2 (by decide) (by decide) m7_141) <|
  @step_up 7 1 14 29 (@triangle 7 1 14 29 1 (by decide) (by decide) m7_142) (@triangle 7 1 14 29 2 (by decide) (by decide) m7_143) <|
  @step_up 7 1 14 30 (@triangle 7 1 14 30 1 (by decide) (by decide) m7_144) (@triangle 7 1 14 30 2 (by decide) (by decide) m7_145) <|
  @step_up 7 1 14 31 (@triangle 7 1 14 31 1 (by decide) (by decide) m7_146) (@triangle 7 1 14 31 2 (by decide) (by decide) m7_147) <|
  @step_up 7 1 14 32 (@triangle 7 1 14 32 1 (by decide) (by decide) m7_148) (@triangle 7 1 14 32 2 (by decide) (by decide) m7_149) <|
  @step_up 7 1 14 33 (@triangle 7 1 14 33 1 (by decide) (by decide) m7_150) (@triangle 7 1 14 33 2 (by decide) (by decide) m7_151) <|
  (@high_out 7 1 14 34 (by decide) (by decide))
theorem edge7_14 : Tail 7 14 := strip (by decide) band7_14 edge7_15

theorem band7_13 : Above 7 1 13 19 :=
  @step_up 7 1 13 19 (@triangle 7 1 13 19 1 (by decide) (by decide) m7_96) (@triangle 7 1 13 19 2 (by decide) (by decide) m7_97) <|
  @step_up 7 1 13 20 (@triangle 7 1 13 20 1 (by decide) (by decide) m7_98) (@triangle 7 1 13 20 2 (by decide) (by decide) m7_99) <|
  @step_up 7 1 13 21 (@triangle 7 1 13 21 1 (by decide) (by decide) m7_100) (@triangle 7 1 13 21 2 (by decide) (by decide) m7_101) <|
  @step_up 7 1 13 22 (@triangle 7 1 13 22 1 (by decide) (by decide) m7_102) (@triangle 7 1 13 22 2 (by decide) (by decide) m7_103) <|
  @step_up 7 1 13 23 (@triangle 7 1 13 23 1 (by decide) (by decide) m7_104) (@triangle 7 1 13 23 2 (by decide) (by decide) m7_105) <|
  @step_up 7 1 13 24 (@triangle 7 1 13 24 1 (by decide) (by decide) m7_106) (@triangle 7 1 13 24 2 (by decide) (by decide) m7_107) <|
  @step_up 7 1 13 25 (@triangle 7 1 13 25 1 (by decide) (by decide) m7_108) (@triangle 7 1 13 25 2 (by decide) (by decide) m7_109) <|
  @step_up 7 1 13 26 (@triangle 7 1 13 26 1 (by decide) (by decide) m7_110) (@triangle 7 1 13 26 2 (by decide) (by decide) m7_111) <|
  @step_up 7 1 13 27 (@triangle 7 1 13 27 1 (by decide) (by decide) m7_112) (@triangle 7 1 13 27 2 (by decide) (by decide) m7_113) <|
  @step_up 7 1 13 28 (@triangle 7 1 13 28 1 (by decide) (by decide) m7_114) (@triangle 7 1 13 28 2 (by decide) (by decide) m7_115) <|
  @step_up 7 1 13 29 (@triangle 7 1 13 29 1 (by decide) (by decide) m7_116) (@triangle 7 1 13 29 2 (by decide) (by decide) m7_117) <|
  @step_up 7 1 13 30 (@triangle 7 1 13 30 1 (by decide) (by decide) m7_118) (@triangle 7 1 13 30 2 (by decide) (by decide) m7_119) <|
  @step_up 7 1 13 31 (@triangle 7 1 13 31 1 (by decide) (by decide) m7_120) (@triangle 7 1 13 31 2 (by decide) (by decide) m7_121) <|
  @step_up 7 1 13 32 (@triangle 7 1 13 32 1 (by decide) (by decide) m7_122) (@triangle 7 1 13 32 2 (by decide) (by decide) m7_123) <|
  @step_up 7 1 13 33 (@triangle 7 1 13 33 1 (by decide) (by decide) m7_124) (@triangle 7 1 13 33 2 (by decide) (by decide) m7_125) <|
  (@high_out 7 1 13 34 (by decide) (by decide))
theorem edge7_13 : Tail 7 13 := strip (by decide) band7_13 edge7_14

theorem band7_12 : Above 7 1 12 18 :=
  @step_up 7 1 12 18 (@triangle 7 1 12 18 1 (by decide) (by decide) m7_64) (@triangle 7 1 12 18 2 (by decide) (by decide) m7_65) <|
  @step_up 7 1 12 19 (@triangle 7 1 12 19 1 (by decide) (by decide) m7_66) (@triangle 7 1 12 19 2 (by decide) (by decide) m7_67) <|
  @step_up 7 1 12 20 (@triangle 7 1 12 20 1 (by decide) (by decide) m7_68) (@triangle 7 1 12 20 2 (by decide) (by decide) m7_69) <|
  @step_up 7 1 12 21 (@triangle 7 1 12 21 1 (by decide) (by decide) m7_70) (@triangle 7 1 12 21 2 (by decide) (by decide) m7_71) <|
  @step_up 7 1 12 22 (@triangle 7 1 12 22 1 (by decide) (by decide) m7_72) (@triangle 7 1 12 22 2 (by decide) (by decide) m7_73) <|
  @step_up 7 1 12 23 (@triangle 7 1 12 23 1 (by decide) (by decide) m7_74) (@triangle 7 1 12 23 2 (by decide) (by decide) m7_75) <|
  @step_up 7 1 12 24 (@triangle 7 1 12 24 1 (by decide) (by decide) m7_76) (@triangle 7 1 12 24 2 (by decide) (by decide) m7_77) <|
  @step_up 7 1 12 25 (@triangle 7 1 12 25 1 (by decide) (by decide) m7_78) (@triangle 7 1 12 25 2 (by decide) (by decide) m7_79) <|
  @step_up 7 1 12 26 (@triangle 7 1 12 26 1 (by decide) (by decide) m7_80) (@triangle 7 1 12 26 2 (by decide) (by decide) m7_81) <|
  @step_up 7 1 12 27 (@triangle 7 1 12 27 1 (by decide) (by decide) m7_82) (@triangle 7 1 12 27 2 (by decide) (by decide) m7_83) <|
  @step_up 7 1 12 28 (@triangle 7 1 12 28 1 (by decide) (by decide) m7_84) (@triangle 7 1 12 28 2 (by decide) (by decide) m7_85) <|
  @step_up 7 1 12 29 (@triangle 7 1 12 29 1 (by decide) (by decide) m7_86) (@triangle 7 1 12 29 2 (by decide) (by decide) m7_87) <|
  @step_up 7 1 12 30 (@triangle 7 1 12 30 1 (by decide) (by decide) m7_88) (@triangle 7 1 12 30 2 (by decide) (by decide) m7_89) <|
  @step_up 7 1 12 31 (@triangle 7 1 12 31 1 (by decide) (by decide) m7_90) (@triangle 7 1 12 31 2 (by decide) (by decide) m7_91) <|
  @step_up 7 1 12 32 (@triangle 7 1 12 32 1 (by decide) (by decide) m7_92) (@triangle 7 1 12 32 2 (by decide) (by decide) m7_93) <|
  @step_up 7 1 12 33 (@triangle 7 1 12 33 1 (by decide) (by decide) m7_94) (@triangle 7 1 12 33 2 (by decide) (by decide) m7_95) <|
  (@high_out 7 1 12 34 (by decide) (by decide))
theorem edge7_12 : Tail 7 12 := strip (by decide) band7_12 edge7_13

theorem band7_11 : Above 7 1 11 16 :=
  @step_up 7 1 11 16 (@triangle 7 1 11 16 1 (by decide) (by decide) m7_30) (@triangle 7 1 11 16 2 (by decide) (by decide) m7_31) <|
  @step_up 7 1 11 17 (@triangle 7 1 11 17 1 (by decide) (by decide) m7_32) (@triangle 7 1 11 17 2 (by decide) (by decide) m7_33) <|
  @step_up 7 1 11 18 (@triangle 7 1 11 18 1 (by decide) (by decide) m7_34) (@triangle 7 1 11 18 2 (by decide) (by decide) m7_35) <|
  @step_up 7 1 11 19 (@triangle 7 1 11 19 1 (by decide) (by decide) m7_36) (@triangle 7 1 11 19 2 (by decide) (by decide) m7_37) <|
  @step_up 7 1 11 20 (@triangle 7 1 11 20 1 (by decide) (by decide) m7_38) (@triangle 7 1 11 20 2 (by decide) (by decide) m7_39) <|
  @step_up 7 1 11 21 (@triangle 7 1 11 21 1 (by decide) (by decide) m7_40) (@triangle 7 1 11 21 2 (by decide) (by decide) m7_41) <|
  @step_up 7 1 11 22 (@triangle 7 1 11 22 1 (by decide) (by decide) m7_42) (@triangle 7 1 11 22 2 (by decide) (by decide) m7_43) <|
  @step_up 7 1 11 23 (@triangle 7 1 11 23 1 (by decide) (by decide) m7_44) (@triangle 7 1 11 23 2 (by decide) (by decide) m7_45) <|
  @step_up 7 1 11 24 (@triangle 7 1 11 24 1 (by decide) (by decide) m7_46) (@triangle 7 1 11 24 2 (by decide) (by decide) m7_47) <|
  @step_up 7 1 11 25 (@triangle 7 1 11 25 1 (by decide) (by decide) m7_48) (@triangle 7 1 11 25 2 (by decide) (by decide) m7_49) <|
  @step_up 7 1 11 26 (@triangle 7 1 11 26 1 (by decide) (by decide) m7_50) (@triangle 7 1 11 26 2 (by decide) (by decide) m7_51) <|
  @step_up 7 1 11 27 (@triangle 7 1 11 27 1 (by decide) (by decide) m7_52) (@triangle 7 1 11 27 2 (by decide) (by decide) m7_53) <|
  @step_up 7 1 11 28 (@triangle 7 1 11 28 1 (by decide) (by decide) m7_54) (@triangle 7 1 11 28 2 (by decide) (by decide) m7_55) <|
  @step_up 7 1 11 29 (@triangle 7 1 11 29 1 (by decide) (by decide) m7_56) (@triangle 7 1 11 29 2 (by decide) (by decide) m7_57) <|
  @step_up 7 1 11 30 (@triangle 7 1 11 30 1 (by decide) (by decide) m7_58) (@triangle 7 1 11 30 2 (by decide) (by decide) m7_59) <|
  @step_up 7 1 11 31 (@triangle 7 1 11 31 1 (by decide) (by decide) m7_60) (@triangle 7 1 11 31 2 (by decide) (by decide) m7_61) <|
  @step_up 7 1 11 32 (@triangle 7 1 11 32 1 (by decide) (by decide) m7_62) (@triangle 7 1 11 32 2 (by decide) (by decide) m7_63) <|
  (@only_three 7 1 11 33 81 (by decide) (by decide) m7_641)
theorem edge7_11 : Tail 7 11 := strip (by decide) band7_11 edge7_12

theorem band7_10 : Above 7 1 10 15 :=
  @step_up 7 1 10 15 (@triangle 7 1 10 15 1 (by decide) (by decide) m7_0) (@triangle 7 1 10 15 2 (by decide) (by decide) m7_1) <|
  @step_up 7 1 10 16 (@triangle 7 1 10 16 1 (by decide) (by decide) m7_2) (@triangle 7 1 10 16 2 (by decide) (by decide) m7_3) <|
  @step_up 7 1 10 17 (@triangle 7 1 10 17 1 (by decide) (by decide) m7_4) (@triangle 7 1 10 17 2 (by decide) (by decide) m7_5) <|
  @step_up 7 1 10 18 (@triangle 7 1 10 18 1 (by decide) (by decide) m7_6) (@triangle 7 1 10 18 2 (by decide) (by decide) m7_7) <|
  @step_up 7 1 10 19 (@triangle 7 1 10 19 1 (by decide) (by decide) m7_8) (@triangle 7 1 10 19 2 (by decide) (by decide) m7_9) <|
  @step_up 7 1 10 20 (@triangle 7 1 10 20 1 (by decide) (by decide) m7_10) (@triangle 7 1 10 20 2 (by decide) (by decide) m7_11) <|
  @step_up 7 1 10 21 (@triangle 7 1 10 21 1 (by decide) (by decide) m7_12) (@triangle 7 1 10 21 2 (by decide) (by decide) m7_13) <|
  @step_up 7 1 10 22 (@triangle 7 1 10 22 1 (by decide) (by decide) m7_14) (@triangle 7 1 10 22 2 (by decide) (by decide) m7_15) <|
  @step_up 7 1 10 23 (@triangle 7 1 10 23 1 (by decide) (by decide) m7_16) (@triangle 7 1 10 23 2 (by decide) (by decide) m7_17) <|
  @step_up 7 1 10 24 (@triangle 7 1 10 24 1 (by decide) (by decide) m7_18) (@triangle 7 1 10 24 2 (by decide) (by decide) m7_19) <|
  @step_up 7 1 10 25 (@triangle 7 1 10 25 1 (by decide) (by decide) m7_20) (@triangle 7 1 10 25 2 (by decide) (by decide) m7_21) <|
  @step_up 7 1 10 26 (@triangle 7 1 10 26 1 (by decide) (by decide) m7_22) (@triangle 7 1 10 26 2 (by decide) (by decide) m7_23) <|
  @step_up 7 1 10 27 (@triangle 7 1 10 27 1 (by decide) (by decide) m7_24) (@triangle 7 1 10 27 2 (by decide) (by decide) m7_25) <|
  @step_up 7 1 10 28 (@triangle 7 1 10 28 1 (by decide) (by decide) m7_26) (@triangle 7 1 10 28 2 (by decide) (by decide) m7_27) <|
  @step_up 7 1 10 29 (@triangle 7 1 10 29 1 (by decide) (by decide) m7_28) (@triangle 7 1 10 29 2 (by decide) (by decide) m7_29) <|
  (@only_three 7 1 10 30 74 (by decide) (by decide) m7_640)
theorem edge7_10 : Tail 7 10 := strip (by decide) band7_10 edge7_11

theorem band7_9 : Above 7 1 9 13 :=
  @step_up 7 1 9 13 (@triangle 7 1 9 13 1 (by decide) (by decide) m7_326) (@triangle 7 1 9 13 2 (by decide) (by decide) m7_327) <|
  @step_up 7 1 9 14 (@triangle 7 1 9 14 1 (by decide) (by decide) m7_328) (@triangle 7 1 9 14 2 (by decide) (by decide) m7_329) <|
  @step_up 7 1 9 15 (@triangle 7 1 9 15 1 (by decide) (by decide) m7_330) (@triangle 7 1 9 15 2 (by decide) (by decide) m7_331) <|
  @step_up 7 1 9 16 (@triangle 7 1 9 16 1 (by decide) (by decide) m7_332) (@triangle 7 1 9 16 2 (by decide) (by decide) m7_333) <|
  @step_up 7 1 9 17 (@triangle 7 1 9 17 1 (by decide) (by decide) m7_334) (@triangle 7 1 9 17 2 (by decide) (by decide) m7_335) <|
  @step_up 7 1 9 18 (@triangle 7 1 9 18 1 (by decide) (by decide) m7_336) (@triangle 7 1 9 18 2 (by decide) (by decide) m7_337) <|
  @step_up 7 1 9 19 (@split_one 7 1 9 19 (@triangle 7 2 18 38 1 (by decide) (by decide) m7_453) (@triangle 7 2 19 39 1 (by decide) (by decide) m7_456) (@triangle 7 2 18 39 1 (by decide) (by decide) m7_454) (@triangle 7 2 18 39 2 (by decide) (by decide) m7_455)) (@triangle 7 1 9 19 2 (by decide) (by decide) m7_338) <|
  @step_up 7 1 9 20 (@triangle 7 1 9 20 1 (by decide) (by decide) m7_339) (@triangle 7 1 9 20 2 (by decide) (by decide) m7_340) <|
  @step_up 7 1 9 21 (@triangle 7 1 9 21 1 (by decide) (by decide) m7_341) (@triangle 7 1 9 21 2 (by decide) (by decide) m7_342) <|
  @step_up 7 1 9 22 (@triangle 7 1 9 22 1 (by decide) (by decide) m7_343) (@triangle 7 1 9 22 2 (by decide) (by decide) m7_344) <|
  @step_up 7 1 9 23 (@triangle 7 1 9 23 1 (by decide) (by decide) m7_345) (@triangle 7 1 9 23 2 (by decide) (by decide) m7_346) <|
  @step_up 7 1 9 24 (@triangle 7 1 9 24 1 (by decide) (by decide) m7_347) (@triangle 7 1 9 24 2 (by decide) (by decide) m7_348) <|
  @step_up 7 1 9 25 (@triangle 7 1 9 25 1 (by decide) (by decide) m7_349) (@triangle 7 1 9 25 2 (by decide) (by decide) m7_350) <|
  @step_up 7 1 9 26 (@triangle 7 1 9 26 1 (by decide) (by decide) m7_351) (@triangle 7 1 9 26 2 (by decide) (by decide) m7_352) <|
  (@only_three 7 1 9 27 66 (by decide) (by decide) m7_649)
theorem edge7_9 : Tail 7 9 := strip (by decide) band7_9 edge7_10

theorem band7_8 : Above 7 1 8 12 :=
  @step_up 7 1 8 12 (@triangle 7 1 8 12 1 (by decide) (by decide) m7_304) (@triangle 7 1 8 12 2 (by decide) (by decide) m7_305) <|
  @step_up 7 1 8 13 (@triangle 7 1 8 13 1 (by decide) (by decide) m7_306) (@triangle 7 1 8 13 2 (by decide) (by decide) m7_307) <|
  @step_up 7 1 8 14 (@triangle 7 1 8 14 1 (by decide) (by decide) m7_308) (@triangle 7 1 8 14 2 (by decide) (by decide) m7_309) <|
  @step_up 7 1 8 15 (@split_one 7 1 8 15 (@triangle 7 2 16 30 1 (by decide) (by decide) m7_445) (@triangle 7 2 17 31 1 (by decide) (by decide) m7_451) (@triangle 7 2 16 31 1 (by decide) (by decide) m7_446) (@triangle 7 2 16 31 2 (by decide) (by decide) m7_447)) (@triangle 7 1 8 15 2 (by decide) (by decide) m7_310) <|
  @step_up 7 1 8 16 (@split_one 7 1 8 16 (@triangle 7 2 16 32 1 (by decide) (by decide) m7_448) (@triangle 7 2 17 33 1 (by decide) (by decide) m7_452) (@triangle 7 2 16 33 1 (by decide) (by decide) m7_449) (@triangle 7 2 16 33 2 (by decide) (by decide) m7_450)) (@triangle 7 1 8 16 2 (by decide) (by decide) m7_311) <|
  @step_up 7 1 8 17 (@triangle 7 1 8 17 1 (by decide) (by decide) m7_312) (@triangle 7 1 8 17 2 (by decide) (by decide) m7_313) <|
  @step_up 7 1 8 18 (@triangle 7 1 8 18 1 (by decide) (by decide) m7_314) (@triangle 7 1 8 18 2 (by decide) (by decide) m7_315) <|
  @step_up 7 1 8 19 (@triangle 7 1 8 19 1 (by decide) (by decide) m7_316) (@triangle 7 1 8 19 2 (by decide) (by decide) m7_317) <|
  @step_up 7 1 8 20 (@triangle 7 1 8 20 1 (by decide) (by decide) m7_318) (@triangle 7 1 8 20 2 (by decide) (by decide) m7_319) <|
  @step_up 7 1 8 21 (@triangle 7 1 8 21 1 (by decide) (by decide) m7_320) (@triangle 7 1 8 21 2 (by decide) (by decide) m7_321) <|
  @step_up 7 1 8 22 (@triangle 7 1 8 22 1 (by decide) (by decide) m7_322) (@triangle 7 1 8 22 2 (by decide) (by decide) m7_323) <|
  @step_up 7 1 8 23 (@triangle 7 1 8 23 1 (by decide) (by decide) m7_324) (@triangle 7 1 8 23 2 (by decide) (by decide) m7_325) <|
  (@only_three 7 1 8 24 59 (by decide) (by decide) m7_648)
theorem edge7_8 : Tail 7 8 := strip (by decide) band7_8 edge7_9

theorem band7_7 : Above 7 1 7 10 :=
  @step_up 7 1 7 10 (@triangle 7 1 7 10 1 (by decide) (by decide) m7_287) (@triangle 7 1 7 10 2 (by decide) (by decide) m7_288) <|
  @step_up 7 1 7 11 (@split_one 7 1 7 11 (@triangle 7 2 14 22 1 (by decide) (by decide) m7_425) (@triangle 7 2 15 23 1 (by decide) (by decide) m7_438) (@triangle 7 2 14 23 1 (by decide) (by decide) m7_426) (@triangle 7 2 14 23 2 (by decide) (by decide) m7_427)) (@triangle 7 1 7 11 2 (by decide) (by decide) m7_289) <|
  @step_up 7 1 7 12 (@triangle 7 1 7 12 1 (by decide) (by decide) m7_290) (@triangle 7 1 7 12 2 (by decide) (by decide) m7_291) <|
  @step_up 7 1 7 13 (@split_one 7 1 7 13 (@triangle 7 2 14 26 1 (by decide) (by decide) m7_428) (@triangle 7 2 15 27 1 (by decide) (by decide) m7_439) (@triangle 7 2 14 27 1 (by decide) (by decide) m7_429) (@triangle 7 2 14 27 2 (by decide) (by decide) m7_430)) (@triangle 7 1 7 13 2 (by decide) (by decide) m7_292) <|
  @step_up 7 1 7 14 (@triangle 7 1 7 14 1 (by decide) (by decide) m7_293) (@triangle 7 1 7 14 2 (by decide) (by decide) m7_294) <|
  @step_up 7 1 7 15 (@split_one 7 1 7 15 (@triangle 7 2 14 30 1 (by decide) (by decide) m7_431) (@triangle 7 2 15 31 1 (by decide) (by decide) m7_442) (@triangle 7 2 14 31 1 (by decide) (by decide) m7_433) (@triangle 7 2 14 31 2 (by decide) (by decide) m7_434)) (@split_two 7 1 7 15 (@triangle 7 2 14 30 2 (by decide) (by decide) m7_432) (@triangle 7 2 15 31 2 (by decide) (by decide) m7_443) (@triangle 7 2 15 30 1 (by decide) (by decide) m7_440) (@triangle 7 2 15 30 2 (by decide) (by decide) m7_441)) <|
  @step_up 7 1 7 16 (@split_one 7 1 7 16 (@triangle 7 2 14 32 1 (by decide) (by decide) m7_435) (@triangle 7 2 15 33 1 (by decide) (by decide) m7_444) (@triangle 7 2 14 33 1 (by decide) (by decide) m7_436) (@triangle 7 2 14 33 2 (by decide) (by decide) m7_437)) (@triangle 7 1 7 16 2 (by decide) (by decide) m7_295) <|
  @step_up 7 1 7 17 (@triangle 7 1 7 17 1 (by decide) (by decide) m7_296) (@triangle 7 1 7 17 2 (by decide) (by decide) m7_297) <|
  @step_up 7 1 7 18 (@triangle 7 1 7 18 1 (by decide) (by decide) m7_298) (@triangle 7 1 7 18 2 (by decide) (by decide) m7_299) <|
  @step_up 7 1 7 19 (@triangle 7 1 7 19 1 (by decide) (by decide) m7_300) (@triangle 7 1 7 19 2 (by decide) (by decide) m7_301) <|
  @step_up 7 1 7 20 (@triangle 7 1 7 20 1 (by decide) (by decide) m7_302) (@triangle 7 1 7 20 2 (by decide) (by decide) m7_303) <|
  (@only_three 7 1 7 21 51 (by decide) (by decide) m7_647)
theorem edge7_7 : Tail 7 7 := strip (by decide) band7_7 edge7_8

theorem band7_6 : Above 7 1 6 9 :=
  @step_up 7 1 6 9 (@triangle 7 1 6 9 1 (by decide) (by decide) m7_285) (@triangle 7 1 6 9 2 (by decide) (by decide) m7_286) <|
  @step_up 7 1 6 10 (@split_one 7 1 6 10 (@triangle 7 2 12 20 1 (by decide) (by decide) m7_393) (@triangle 7 2 13 21 1 (by decide) (by decide) m7_411) (@triangle 7 2 12 21 1 (by decide) (by decide) m7_394) (@triangle 7 2 12 21 2 (by decide) (by decide) m7_395)) (@triangle 7 1 6 10 2 (by decide) (by decide) m7_277) <|
  @step_up 7 1 6 11 (@split_one 7 1 6 11 (@triangle 7 2 12 22 1 (by decide) (by decide) m7_396) (@triangle 7 2 13 23 1 (by decide) (by decide) m7_414) (@triangle 7 2 12 23 1 (by decide) (by decide) m7_398) (@triangle 7 2 12 23 2 (by decide) (by decide) m7_399)) (@split_two 7 1 6 11 (@triangle 7 2 12 22 2 (by decide) (by decide) m7_397) (@triangle 7 2 13 23 2 (by decide) (by decide) m7_415) (@triangle 7 2 13 22 1 (by decide) (by decide) m7_412) (@triangle 7 2 13 22 2 (by decide) (by decide) m7_413)) <|
  @step_up 7 1 6 12 (@split_one 7 1 6 12 (@triangle 7 2 12 24 1 (by decide) (by decide) m7_400) (@triangle 7 2 13 25 1 (by decide) (by decide) m7_416) (@triangle 7 2 12 25 1 (by decide) (by decide) m7_401) (@triangle 7 2 12 25 2 (by decide) (by decide) m7_402)) (@triangle 7 1 6 12 2 (by decide) (by decide) m7_278) <|
  @step_up 7 1 6 13 (@split_one 7 1 6 13 (@triangle 7 2 12 26 1 (by decide) (by decide) m7_403) (@triangle 7 2 13 27 1 (by decide) (by decide) m7_419) (@triangle 7 2 12 27 1 (by decide) (by decide) m7_405) (@triangle 7 2 12 27 2 (by decide) (by decide) m7_406)) (@split_two 7 1 6 13 (@triangle 7 2 12 26 2 (by decide) (by decide) m7_404) (@triangle 7 2 13 27 2 (by decide) (by decide) m7_420) (@triangle 7 2 13 26 1 (by decide) (by decide) m7_417) (@triangle 7 2 13 26 2 (by decide) (by decide) m7_418)) <|
  @step_up 7 1 6 14 (@triangle 7 1 6 14 1 (by decide) (by decide) m7_279) (@triangle 7 1 6 14 2 (by decide) (by decide) m7_280) <|
  @step_up 7 1 6 15 (@split_one 7 1 6 15 (@triangle 7 2 12 30 1 (by decide) (by decide) m7_407) (@triangle 7 2 13 31 1 (by decide) (by decide) m7_423) (@triangle 7 2 12 31 1 (by decide) (by decide) m7_409) (@triangle 7 2 12 31 2 (by decide) (by decide) m7_410)) (@split_two 7 1 6 15 (@triangle 7 2 12 30 2 (by decide) (by decide) m7_408) (@triangle 7 2 13 31 2 (by decide) (by decide) m7_424) (@triangle 7 2 13 30 1 (by decide) (by decide) m7_421) (@triangle 7 2 13 30 2 (by decide) (by decide) m7_422)) <|
  @step_up 7 1 6 16 (@triangle 7 1 6 16 1 (by decide) (by decide) m7_281) (@triangle 7 1 6 16 2 (by decide) (by decide) m7_282) <|
  @step_up 7 1 6 17 (@triangle 7 1 6 17 1 (by decide) (by decide) m7_283) (@triangle 7 1 6 17 2 (by decide) (by decide) m7_284) <|
  (@only_three 7 1 6 18 44 (by decide) (by decide) m7_646)
theorem edge7_6 : Tail 7 6 := strip (by decide) band7_6 edge7_7

theorem band7_5 : Above 7 1 5 7 :=
  @step_up 7 1 5 7 (@triangle 7 1 5 7 1 (by decide) (by decide) m7_273) (@triangle 7 1 5 7 2 (by decide) (by decide) m7_274) <|
  @step_up 7 1 5 8 (@split_one 7 1 5 8 (@triangle 7 2 10 16 1 (by decide) (by decide) m7_353) (@triangle 7 2 11 17 1 (by decide) (by decide) m7_375) (@triangle 7 2 10 17 1 (by decide) (by decide) m7_354) (@triangle 7 2 10 17 2 (by decide) (by decide) m7_355)) (@triangle 7 1 5 8 2 (by decide) (by decide) m7_275) <|
  @step_up 7 1 5 9 (@split_one 7 1 5 9 (@triangle 7 2 10 18 1 (by decide) (by decide) m7_356) (@triangle 7 2 11 19 1 (by decide) (by decide) m7_376) (@triangle 7 2 10 19 1 (by decide) (by decide) m7_357) (@triangle 7 2 10 19 2 (by decide) (by decide) m7_358)) (@triangle 7 1 5 9 2 (by decide) (by decide) m7_276) <|
  @step_up 7 1 5 10 (@split_one 7 1 5 10 (@triangle 7 2 10 20 1 (by decide) (by decide) m7_359) (@triangle 7 2 11 21 1 (by decide) (by decide) m7_379) (@triangle 7 2 10 21 1 (by decide) (by decide) m7_361) (@triangle 7 2 10 21 2 (by decide) (by decide) m7_362)) (@split_two 7 1 5 10 (@triangle 7 2 10 20 2 (by decide) (by decide) m7_360) (@triangle 7 2 11 21 2 (by decide) (by decide) m7_380) (@triangle 7 2 11 20 1 (by decide) (by decide) m7_377) (@triangle 7 2 11 20 2 (by decide) (by decide) m7_378)) <|
  @step_up 7 1 5 11 (@split_one 7 1 5 11 (@triangle 7 2 10 22 1 (by decide) (by decide) m7_363) (@triangle 7 2 11 23 1 (by decide) (by decide) m7_383) (@triangle 7 2 10 23 1 (by decide) (by decide) m7_365) (@triangle 7 2 10 23 2 (by decide) (by decide) m7_366)) (@split_two 7 1 5 11 (@triangle 7 2 10 22 2 (by decide) (by decide) m7_364) (@triangle 7 2 11 23 2 (by decide) (by decide) m7_384) (@triangle 7 2 11 22 1 (by decide) (by decide) m7_381) (@triangle 7 2 11 22 2 (by decide) (by decide) m7_382)) <|
  @step_up 7 1 5 12 (@split_one 7 1 5 12 (@triangle 7 2 10 24 1 (by decide) (by decide) m7_367) (@triangle 7 2 11 25 1 (by decide) (by decide) m7_387) (@triangle 7 2 10 25 1 (by decide) (by decide) m7_369) (@triangle 7 2 10 25 2 (by decide) (by decide) m7_370)) (@split_two 7 1 5 12 (@triangle 7 2 10 24 2 (by decide) (by decide) m7_368) (@triangle 7 2 11 25 2 (by decide) (by decide) m7_388) (@triangle 7 2 11 24 1 (by decide) (by decide) m7_385) (@triangle 7 2 11 24 2 (by decide) (by decide) m7_386)) <|
  @step_up 7 1 5 13 (@split_one 7 1 5 13 (@triangle 7 2 10 26 1 (by decide) (by decide) m7_371) (@triangle 7 2 11 27 1 (by decide) (by decide) m7_391) (@triangle 7 2 10 27 1 (by decide) (by decide) m7_373) (@triangle 7 2 10 27 2 (by decide) (by decide) m7_374)) (@split_two 7 1 5 13 (@triangle 7 2 10 26 2 (by decide) (by decide) m7_372) (@triangle 7 2 11 27 2 (by decide) (by decide) m7_392) (@triangle 7 2 11 26 1 (by decide) (by decide) m7_389) (@triangle 7 2 11 26 2 (by decide) (by decide) m7_390)) <|
  @step_up 7 1 5 14 (@triangle 7 1 5 14 1 (by decide) (by decide) m7_271) (@triangle 7 1 5 14 2 (by decide) (by decide) m7_272) <|
  (@only_three 7 1 5 15 36 (by decide) (by decide) m7_645)
theorem edge7_5 : Tail 7 5 := strip (by decide) band7_5 edge7_6

theorem band7_4 : Above 7 1 4 6 :=
  @step_up 7 1 4 6 (@split_one 7 1 4 6 (@triangle 7 2 8 12 1 (by decide) (by decide) m7_537) (@triangle 7 2 9 13 1 (by decide) (by decide) m7_559) (@triangle 7 2 8 13 1 (by decide) (by decide) m7_538) (@triangle 7 2 8 13 2 (by decide) (by decide) m7_539)) (@triangle 7 1 4 6 2 (by decide) (by decide) m7_269) <|
  @step_up 7 1 4 7 (@split_one 7 1 4 7 (@triangle 7 2 8 14 1 (by decide) (by decide) m7_540) (@triangle 7 2 9 15 1 (by decide) (by decide) m7_560) (@triangle 7 2 8 15 1 (by decide) (by decide) m7_541) (@triangle 7 2 8 15 2 (by decide) (by decide) m7_542)) (@triangle 7 1 4 7 2 (by decide) (by decide) m7_270) <|
  @step_up 7 1 4 8 (@split_one 7 1 4 8 (@triangle 7 2 8 16 1 (by decide) (by decide) m7_543) (@triangle 7 2 9 17 1 (by decide) (by decide) m7_563) (@triangle 7 2 8 17 1 (by decide) (by decide) m7_545) (@triangle 7 2 8 17 2 (by decide) (by decide) m7_546)) (@split_two 7 1 4 8 (@triangle 7 2 8 16 2 (by decide) (by decide) m7_544) (@triangle 7 2 9 17 2 (by decide) (by decide) m7_564) (@triangle 7 2 9 16 1 (by decide) (by decide) m7_561) (@triangle 7 2 9 16 2 (by decide) (by decide) m7_562)) <|
  @step_up 7 1 4 9 (@split_one 7 1 4 9 (@triangle 7 2 8 18 1 (by decide) (by decide) m7_547) (@triangle 7 2 9 19 1 (by decide) (by decide) m7_567) (@triangle 7 2 8 19 1 (by decide) (by decide) m7_549) (@triangle 7 2 8 19 2 (by decide) (by decide) m7_550)) (@split_two 7 1 4 9 (@triangle 7 2 8 18 2 (by decide) (by decide) m7_548) (@triangle 7 2 9 19 2 (by decide) (by decide) m7_568) (@triangle 7 2 9 18 1 (by decide) (by decide) m7_565) (@triangle 7 2 9 18 2 (by decide) (by decide) m7_566)) <|
  @step_up 7 1 4 10 (@split_one 7 1 4 10 (@triangle 7 2 8 20 1 (by decide) (by decide) m7_551) (@triangle 7 2 9 21 1 (by decide) (by decide) m7_571) (@triangle 7 2 8 21 1 (by decide) (by decide) m7_553) (@triangle 7 2 8 21 2 (by decide) (by decide) m7_554)) (@split_two 7 1 4 10 (@triangle 7 2 8 20 2 (by decide) (by decide) m7_552) (@triangle 7 2 9 21 2 (by decide) (by decide) m7_572) (@triangle 7 2 9 20 1 (by decide) (by decide) m7_569) (@triangle 7 2 9 20 2 (by decide) (by decide) m7_570)) <|
  @step_up 7 1 4 11 (@split_one 7 1 4 11 (@triangle 7 2 8 22 1 (by decide) (by decide) m7_555) (@triangle 7 2 9 23 1 (by decide) (by decide) m7_575) (@triangle 7 2 8 23 1 (by decide) (by decide) m7_557) (@triangle 7 2 8 23 2 (by decide) (by decide) m7_558)) (@split_two 7 1 4 11 (@triangle 7 2 8 22 2 (by decide) (by decide) m7_556) (@triangle 7 2 9 23 2 (by decide) (by decide) m7_576) (@triangle 7 2 9 22 1 (by decide) (by decide) m7_573) (@triangle 7 2 9 22 2 (by decide) (by decide) m7_574)) <|
  @step_up 7 1 4 12 (@triangle 7 1 4 12 1 (by decide) (by decide) m7_261) (@triangle 7 1 4 12 2 (by decide) (by decide) m7_262) <|
  @step_up 7 1 4 13 (@triangle 7 1 4 13 1 (by decide) (by decide) m7_263) (@triangle 7 1 4 13 2 (by decide) (by decide) m7_264) <|
  @step_up 7 1 4 14 (@triangle 7 1 4 14 1 (by decide) (by decide) m7_265) (@triangle 7 1 4 14 2 (by decide) (by decide) m7_266) <|
  @step_up 7 1 4 15 (@triangle 7 1 4 15 1 (by decide) (by decide) m7_267) (@triangle 7 1 4 15 2 (by decide) (by decide) m7_268) <|
  (@only_three 7 1 4 16 39 (by decide) (by decide) m7_644)
theorem edge7_4 : Tail 7 4 := strip (by decide) band7_4 edge7_5

theorem band7_3 : Above 7 1 3 4 :=
  @step_up 7 1 3 4 (@split_one 7 1 3 4 (@low_out 7 2 6 8 1 (by decide) (by decide)) (@low_out 7 2 7 9 1 (by decide) (by decide)) (@triangle 7 2 6 9 1 (by decide) (by decide) m7_517) (@triangle 7 2 6 9 2 (by decide) (by decide) m7_518)) (@triangle 7 1 3 4 2 (by decide) (by decide) m7_260) <|
  @step_up 7 1 3 5 (@split_one 7 1 3 5 (@triangle 7 2 6 10 1 (by decide) (by decide) m7_500) (@split_one 7 2 7 11 (@triangle 7 4 14 22 1 (by decide) (by decide) m7_613) (@triangle 7 4 15 23 1 (by decide) (by decide) m7_619) (@triangle 7 4 14 23 1 (by decide) (by decide) m7_614) (@triangle 7 4 14 23 2 (by decide) (by decide) m7_615)) (@split_one 7 2 6 11 (@triangle 7 4 12 22 1 (by decide) (by decide) m7_601) (@triangle 7 4 13 23 1 (by decide) (by decide) m7_610) (@triangle 7 4 12 23 1 (by decide) (by decide) m7_603) (@triangle 7 4 12 23 2 (by decide) (by decide) m7_604)) (@split_two 7 2 6 11 (@triangle 7 4 12 22 2 (by decide) (by decide) m7_602) (@triangle 7 4 13 23 2 (by decide) (by decide) m7_611) (@triangle 7 4 13 22 1 (by decide) (by decide) m7_608) (@triangle 7 4 13 22 2 (by decide) (by decide) m7_609))) (@split_two 7 1 3 5 (@triangle 7 2 6 10 2 (by decide) (by decide) m7_501) (@triangle 7 2 7 11 2 (by decide) (by decide) m7_521) (@triangle 7 2 7 10 1 (by decide) (by decide) m7_519) (@triangle 7 2 7 10 2 (by decide) (by decide) m7_520)) <|
  @step_up 7 1 3 6 (@split_one 7 1 3 6 (@triangle 7 2 6 12 1 (by decide) (by decide) m7_502) (@split_one 7 2 7 13 (@triangle 7 4 14 26 1 (by decide) (by decide) m7_616) (@triangle 7 4 15 27 1 (by decide) (by decide) m7_620) (@triangle 7 4 14 27 1 (by decide) (by decide) m7_617) (@triangle 7 4 14 27 2 (by decide) (by decide) m7_618)) (@split_one 7 2 6 13 (@triangle 7 4 12 26 1 (by decide) (by decide) m7_605) (@triangle 7 4 13 27 1 (by decide) (by decide) m7_612) (@triangle 7 4 12 27 1 (by decide) (by decide) m7_606) (@triangle 7 4 12 27 2 (by decide) (by decide) m7_607)) (@triangle 7 2 6 13 2 (by decide) (by decide) m7_504)) (@split_two 7 1 3 6 (@triangle 7 2 6 12 2 (by decide) (by decide) m7_503) (@triangle 7 2 7 13 2 (by decide) (by decide) m7_524) (@triangle 7 2 7 12 1 (by decide) (by decide) m7_522) (@triangle 7 2 7 12 2 (by decide) (by decide) m7_523)) <|
  @step_up 7 1 3 7 (@split_one 7 1 3 7 (@triangle 7 2 6 14 1 (by decide) (by decide) m7_505) (@triangle 7 2 7 15 1 (by decide) (by decide) m7_527) (@triangle 7 2 6 15 1 (by decide) (by decide) m7_507) (@triangle 7 2 6 15 2 (by decide) (by decide) m7_508)) (@split_two 7 1 3 7 (@triangle 7 2 6 14 2 (by decide) (by decide) m7_506) (@triangle 7 2 7 15 2 (by decide) (by decide) m7_528) (@triangle 7 2 7 14 1 (by decide) (by decide) m7_525) (@triangle 7 2 7 14 2 (by decide) (by decide) m7_526)) <|
  @step_up 7 1 3 8 (@split_one 7 1 3 8 (@triangle 7 2 6 16 1 (by decide) (by decide) m7_509) (@triangle 7 2 7 17 1 (by decide) (by decide) m7_531) (@triangle 7 2 6 17 1 (by decide) (by decide) m7_511) (@triangle 7 2 6 17 2 (by decide) (by decide) m7_512)) (@split_two 7 1 3 8 (@triangle 7 2 6 16 2 (by decide) (by decide) m7_510) (@triangle 7 2 7 17 2 (by decide) (by decide) m7_532) (@triangle 7 2 7 16 1 (by decide) (by decide) m7_529) (@triangle 7 2 7 16 2 (by decide) (by decide) m7_530)) <|
  @step_up 7 1 3 9 (@split_one 7 1 3 9 (@triangle 7 2 6 18 1 (by decide) (by decide) m7_513) (@triangle 7 2 7 19 1 (by decide) (by decide) m7_535) (@triangle 7 2 6 19 1 (by decide) (by decide) m7_515) (@triangle 7 2 6 19 2 (by decide) (by decide) m7_516)) (@split_two 7 1 3 9 (@triangle 7 2 6 18 2 (by decide) (by decide) m7_514) (@triangle 7 2 7 19 2 (by decide) (by decide) m7_536) (@triangle 7 2 7 18 1 (by decide) (by decide) m7_533) (@triangle 7 2 7 18 2 (by decide) (by decide) m7_534)) <|
  @step_up 7 1 3 10 (@triangle 7 1 3 10 1 (by decide) (by decide) m7_256) (@triangle 7 1 3 10 2 (by decide) (by decide) m7_257) <|
  @step_up 7 1 3 11 (@triangle 7 1 3 11 1 (by decide) (by decide) m7_258) (@triangle 7 1 3 11 2 (by decide) (by decide) m7_259) <|
  (@only_three 7 1 3 12 29 (by decide) (by decide) m7_643)
theorem edge7_3 : Tail 7 3 := strip (by decide) band7_3 edge7_4

theorem band7_2 : Above 7 1 2 3 :=
  @step_up 7 1 2 3 (@split_one 7 1 2 3 (@triangle 7 2 4 6 1 (by decide) (by decide) m7_484) (@triangle 7 2 5 7 1 (by decide) (by decide) m7_496) (@triangle 7 2 4 7 1 (by decide) (by decide) m7_486) (@triangle 7 2 4 7 2 (by decide) (by decide) m7_487)) (@split_two 7 1 2 3 (@triangle 7 2 4 6 2 (by decide) (by decide) m7_485) (@triangle 7 2 5 7 2 (by decide) (by decide) m7_497) (@low_out 7 2 5 6 1 (by decide) (by decide)) (@low_out 7 2 5 6 2 (by decide) (by decide))) <|
  @step_up 7 1 2 4 (@split_one 7 1 2 4 (@split_one 7 2 4 8 (@triangle 7 4 8 16 1 (by decide) (by decide) m7_623) (@triangle 7 4 9 17 1 (by decide) (by decide) m7_633) (@triangle 7 4 8 17 1 (by decide) (by decide) m7_625) (@triangle 7 4 8 17 2 (by decide) (by decide) m7_626)) (@split_one 7 2 5 9 (@triangle 7 4 10 18 1 (by decide) (by decide) m7_580) (@triangle 7 4 11 19 1 (by decide) (by decide) m7_592) (@triangle 7 4 10 19 1 (by decide) (by decide) m7_581) (@triangle 7 4 10 19 2 (by decide) (by decide) m7_582)) (@split_one 7 2 4 9 (@triangle 7 4 8 18 1 (by decide) (by decide) m7_627) (@triangle 7 4 9 19 1 (by decide) (by decide) m7_637) (@triangle 7 4 8 19 1 (by decide) (by decide) m7_629) (@triangle 7 4 8 19 2 (by decide) (by decide) m7_630)) (@split_two 7 2 4 9 (@triangle 7 4 8 18 2 (by decide) (by decide) m7_628) (@triangle 7 4 9 19 2 (by decide) (by decide) m7_638) (@triangle 7 4 9 18 1 (by decide) (by decide) m7_635) (@triangle 7 4 9 18 2 (by decide) (by decide) m7_636))) (@split_two 7 1 2 4 (@split_two 7 2 4 8 (@triangle 7 4 8 16 2 (by decide) (by decide) m7_624) (@triangle 7 4 9 17 2 (by decide) (by decide) m7_634) (@triangle 7 4 9 16 1 (by decide) (by decide) m7_631) (@triangle 7 4 9 16 2 (by decide) (by decide) m7_632)) (@triangle 7 2 5 9 2 (by decide) (by decide) m7_499) (@split_one 7 2 5 8 (@triangle 7 4 10 16 1 (by decide) (by decide) m7_577) (@triangle 7 4 11 17 1 (by decide) (by decide) m7_591) (@triangle 7 4 10 17 1 (by decide) (by decide) m7_578) (@triangle 7 4 10 17 2 (by decide) (by decide) m7_579)) (@triangle 7 2 5 8 2 (by decide) (by decide) m7_498)) <|
  @step_up 7 1 2 5 (@split_one 7 1 2 5 (@triangle 7 2 4 10 1 (by decide) (by decide) m7_472) (@split_one 7 2 5 11 (@triangle 7 4 10 22 1 (by decide) (by decide) m7_587) (@triangle 7 4 11 23 1 (by decide) (by decide) m7_599) (@triangle 7 4 10 23 1 (by decide) (by decide) m7_589) (@triangle 7 4 10 23 2 (by decide) (by decide) m7_590)) (@triangle 7 2 4 11 1 (by decide) (by decide) m7_474) (@triangle 7 2 4 11 2 (by decide) (by decide) m7_475)) (@split_two 7 1 2 5 (@triangle 7 2 4 10 2 (by decide) (by decide) m7_473) (@split_two 7 2 5 11 (@triangle 7 4 10 22 2 (by decide) (by decide) m7_588) (@triangle 7 4 11 23 2 (by decide) (by decide) m7_600) (@triangle 7 4 11 22 1 (by decide) (by decide) m7_597) (@triangle 7 4 11 22 2 (by decide) (by decide) m7_598)) (@split_one 7 2 5 10 (@triangle 7 4 10 20 1 (by decide) (by decide) m7_583) (@triangle 7 4 11 21 1 (by decide) (by decide) m7_595) (@triangle 7 4 10 21 1 (by decide) (by decide) m7_585) (@triangle 7 4 10 21 2 (by decide) (by decide) m7_586)) (@split_two 7 2 5 10 (@triangle 7 4 10 20 2 (by decide) (by decide) m7_584) (@triangle 7 4 11 21 2 (by decide) (by decide) m7_596) (@triangle 7 4 11 20 1 (by decide) (by decide) m7_593) (@triangle 7 4 11 20 2 (by decide) (by decide) m7_594))) <|
  @step_up 7 1 2 6 (@split_one 7 1 2 6 (@triangle 7 2 4 12 1 (by decide) (by decide) m7_476) (@triangle 7 2 5 13 1 (by decide) (by decide) m7_490) (@triangle 7 2 4 13 1 (by decide) (by decide) m7_478) (@triangle 7 2 4 13 2 (by decide) (by decide) m7_479)) (@split_two 7 1 2 6 (@triangle 7 2 4 12 2 (by decide) (by decide) m7_477) (@triangle 7 2 5 13 2 (by decide) (by decide) m7_491) (@triangle 7 2 5 12 1 (by decide) (by decide) m7_488) (@triangle 7 2 5 12 2 (by decide) (by decide) m7_489)) <|
  @step_up 7 1 2 7 (@split_one 7 1 2 7 (@triangle 7 2 4 14 1 (by decide) (by decide) m7_480) (@triangle 7 2 5 15 1 (by decide) (by decide) m7_494) (@triangle 7 2 4 15 1 (by decide) (by decide) m7_482) (@triangle 7 2 4 15 2 (by decide) (by decide) m7_483)) (@split_two 7 1 2 7 (@triangle 7 2 4 14 2 (by decide) (by decide) m7_481) (@triangle 7 2 5 15 2 (by decide) (by decide) m7_495) (@triangle 7 2 5 14 1 (by decide) (by decide) m7_492) (@triangle 7 2 5 14 2 (by decide) (by decide) m7_493)) <|
  (@only_three 7 1 2 8 19 (by decide) (by decide) m7_642)
theorem edge7_2 : Tail 7 2 := strip (by decide) band7_2 edge7_3

theorem band7_1 : Above 7 1 1 1 :=
  @step_up 7 1 1 1 (@split_one 7 1 1 1 (@low_out 7 2 2 2 1 (by decide) (by decide)) (@low_out 7 2 3 3 1 (by decide) (by decide)) (@triangle 7 2 2 3 1 (by decide) (by decide) m7_457) (@split_two 7 2 2 3 (@triangle 7 4 4 6 2 (by decide) (by decide) m7_621) (@triangle 7 4 5 7 2 (by decide) (by decide) m7_622) (@low_out 7 4 5 6 1 (by decide) (by decide)) (@low_out 7 4 5 6 2 (by decide) (by decide)))) (@split_two 7 1 1 1 (@low_out 7 2 2 2 2 (by decide) (by decide)) (@low_out 7 2 3 3 2 (by decide) (by decide)) (@low_out 7 2 3 2 1 (by decide) (by decide)) (@low_out 7 2 3 2 2 (by decide) (by decide))) <|
  @step_up 7 1 1 2 (@split_one 7 1 1 2 (@triangle 7 2 2 4 1 (by decide) (by decide) m7_458) (@triangle 7 2 3 5 1 (by decide) (by decide) m7_464) (@triangle 7 2 2 5 1 (by decide) (by decide) m7_460) (@triangle 7 2 2 5 2 (by decide) (by decide) m7_461)) (@split_two 7 1 1 2 (@triangle 7 2 2 4 2 (by decide) (by decide) m7_459) (@triangle 7 2 3 5 2 (by decide) (by decide) m7_465) (@triangle 7 2 3 4 1 (by decide) (by decide) m7_462) (@triangle 7 2 3 4 2 (by decide) (by decide) m7_463)) <|
  @step_up 7 1 1 3 (@split_one 7 1 1 3 (Above.triangle (@only_three 7 2 2 6 14 (by decide) (by decide) m7_650)) (@triangle 7 2 3 7 1 (by decide) (by decide) m7_468) (Above.triangle (@only_three 7 2 2 7 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 7 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 3 (Above.triangle (@only_three 7 2 2 6 14 (by decide) (by decide) m7_650)) (@triangle 7 2 3 7 2 (by decide) (by decide) m7_469) (@triangle 7 2 3 6 1 (by decide) (by decide) m7_466) (@triangle 7 2 3 6 2 (by decide) (by decide) m7_467)) <|
  @step_up 7 1 1 4 (@split_one 7 1 1 4 (Above.triangle (@only_three 7 2 2 8 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 9 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 9 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 9 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 4 (Above.triangle (@only_three 7 2 2 8 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 9 21 (by decide) (by decide) m7_651)) (@triangle 7 2 3 8 1 (by decide) (by decide) m7_470) (@triangle 7 2 3 8 2 (by decide) (by decide) m7_471)) <|
  @step_up 7 1 1 5 (@split_one 7 1 1 5 (Above.triangle (@only_three 7 2 2 10 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 11 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 11 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 11 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 5 (Above.triangle (@only_three 7 2 2 10 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 11 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 10 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 10 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 6 (@split_one 7 1 1 6 (Above.triangle (@only_three 7 2 2 12 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 13 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 13 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 13 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 6 (Above.triangle (@only_three 7 2 2 12 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 13 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 12 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 12 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 7 (@split_one 7 1 1 7 (Above.triangle (@only_three 7 2 2 14 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 15 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 15 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 15 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 7 (Above.triangle (@only_three 7 2 2 14 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 15 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 14 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 14 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 8 (@split_one 7 1 1 8 (Above.triangle (@only_three 7 2 2 16 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 17 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 17 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 17 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 8 (Above.triangle (@only_three 7 2 2 16 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 17 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 16 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 16 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 9 (@split_one 7 1 1 9 (Above.triangle (@only_three 7 2 2 18 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 19 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 19 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 19 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 9 (Above.triangle (@only_three 7 2 2 18 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 19 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 18 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 18 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 10 (@split_one 7 1 1 10 (Above.triangle (@only_three 7 2 2 20 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 21 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 21 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 21 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 10 (Above.triangle (@only_three 7 2 2 20 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 21 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 20 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 20 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 11 (@split_one 7 1 1 11 (Above.triangle (@only_three 7 2 2 22 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 23 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 23 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 23 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 11 (Above.triangle (@only_three 7 2 2 22 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 23 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 22 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 22 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 12 (@split_one 7 1 1 12 (Above.triangle (@only_three 7 2 2 24 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 25 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 25 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 25 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 12 (Above.triangle (@only_three 7 2 2 24 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 25 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 24 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 24 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 13 (@split_one 7 1 1 13 (Above.triangle (@only_three 7 2 2 26 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 27 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 27 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 27 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 13 (Above.triangle (@only_three 7 2 2 26 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 27 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 26 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 26 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 14 (@split_one 7 1 1 14 (Above.triangle (@only_three 7 2 2 28 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 29 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 29 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 29 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 14 (Above.triangle (@only_three 7 2 2 28 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 29 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 28 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 28 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 15 (@split_one 7 1 1 15 (Above.triangle (@only_three 7 2 2 30 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 31 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 31 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 31 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 15 (Above.triangle (@only_three 7 2 2 30 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 31 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 30 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 30 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 16 (@split_one 7 1 1 16 (Above.triangle (@only_three 7 2 2 32 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 33 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 33 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 33 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 16 (Above.triangle (@only_three 7 2 2 32 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 33 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 32 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 32 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 17 (@split_one 7 1 1 17 (Above.triangle (@only_three 7 2 2 34 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 35 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 35 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 35 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 17 (Above.triangle (@only_three 7 2 2 34 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 35 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 34 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 34 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 18 (@split_one 7 1 1 18 (Above.triangle (@only_three 7 2 2 36 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 37 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 37 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 37 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 18 (Above.triangle (@only_three 7 2 2 36 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 37 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 36 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 36 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 19 (@split_one 7 1 1 19 (Above.triangle (@only_three 7 2 2 38 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 39 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 39 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 39 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 19 (Above.triangle (@only_three 7 2 2 38 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 39 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 38 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 38 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 20 (@split_one 7 1 1 20 (Above.triangle (@only_three 7 2 2 40 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 41 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 41 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 41 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 20 (Above.triangle (@only_three 7 2 2 40 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 41 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 40 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 40 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 21 (@split_one 7 1 1 21 (Above.triangle (@only_three 7 2 2 42 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 43 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 43 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 43 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 21 (Above.triangle (@only_three 7 2 2 42 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 43 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 42 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 42 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 22 (@split_one 7 1 1 22 (Above.triangle (@only_three 7 2 2 44 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 45 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 45 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 45 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 22 (Above.triangle (@only_three 7 2 2 44 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 45 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 44 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 44 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 23 (@split_one 7 1 1 23 (Above.triangle (@only_three 7 2 2 46 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 47 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 47 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 47 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 23 (Above.triangle (@only_three 7 2 2 46 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 47 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 46 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 46 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 24 (@split_one 7 1 1 24 (Above.triangle (@only_three 7 2 2 48 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 49 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 49 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 49 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 24 (Above.triangle (@only_three 7 2 2 48 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 49 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 48 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 48 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 25 (@split_one 7 1 1 25 (Above.triangle (@only_three 7 2 2 50 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 51 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 51 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 51 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 25 (Above.triangle (@only_three 7 2 2 50 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 51 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 50 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 50 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 26 (@split_one 7 1 1 26 (Above.triangle (@only_three 7 2 2 52 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 53 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 53 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 53 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 26 (Above.triangle (@only_three 7 2 2 52 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 53 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 52 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 52 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 27 (@split_one 7 1 1 27 (Above.triangle (@only_three 7 2 2 54 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 55 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 55 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 55 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 27 (Above.triangle (@only_three 7 2 2 54 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 55 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 54 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 54 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 28 (@split_one 7 1 1 28 (Above.triangle (@only_three 7 2 2 56 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 57 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 57 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 57 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 28 (Above.triangle (@only_three 7 2 2 56 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 57 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 56 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 56 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 29 (@split_one 7 1 1 29 (Above.triangle (@only_three 7 2 2 58 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 59 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 59 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 59 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 29 (Above.triangle (@only_three 7 2 2 58 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 59 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 58 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 58 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 30 (@split_one 7 1 1 30 (Above.triangle (@only_three 7 2 2 60 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 61 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 61 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 61 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 30 (Above.triangle (@only_three 7 2 2 60 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 61 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 60 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 60 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 31 (@split_one 7 1 1 31 (Above.triangle (@only_three 7 2 2 62 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 63 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 63 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 63 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 31 (Above.triangle (@only_three 7 2 2 62 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 63 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 62 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 62 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 32 (@split_one 7 1 1 32 (Above.triangle (@only_three 7 2 2 64 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 65 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 65 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 65 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 32 (Above.triangle (@only_three 7 2 2 64 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 65 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 64 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 64 21 (by decide) (by decide) m7_651))) <|
  @step_up 7 1 1 33 (@split_one 7 1 1 33 (Above.triangle (@only_three 7 2 2 66 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 67 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 2 67 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 2 67 14 (by decide) (by decide) m7_650))) (@split_two 7 1 1 33 (Above.triangle (@only_three 7 2 2 66 14 (by decide) (by decide) m7_650)) (Above.triangle (@only_three 7 2 3 67 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 66 21 (by decide) (by decide) m7_651)) (Above.triangle (@only_three 7 2 3 66 21 (by decide) (by decide) m7_651))) <|
  (@high_out 7 1 1 34 (by decide) (by decide))
theorem edge7_1 : Tail 7 1 := strip (by decide) band7_1 edge7_2

end Whitney.Maximum
