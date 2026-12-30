import WhitneyLean
import WhitneyWork.IntervalSample
import WhitneyWork.IntervalOrder
import WhitneyWork.IntervalPairs000
import WhitneyWork.IntervalPairs001
import WhitneyWork.IntervalPairs002
import WhitneyWork.IntervalPairs003
import WhitneyWork.IntervalPairs004
import WhitneyWork.IntervalPairs005
import WhitneyWork.IntervalPairs006
import WhitneyWork.IntervalPairs007
import WhitneyWork.IntervalPairs008
import WhitneyWork.IntervalPairs009
import WhitneyWork.IntervalPairs010
import WhitneyWork.IntervalPairs011
import WhitneyWork.IntervalPairs012
import WhitneyWork.IntervalPairs013
import WhitneyWork.IntervalPairs014
import WhitneyWork.IntervalPairs015
import WhitneyWork.IntervalPairs016
import WhitneyWork.IntervalPairs017
import WhitneyWork.IntervalPairs018
import WhitneyWork.IntervalPairs019
import WhitneyWork.IntervalPairs020
import WhitneyWork.IntervalPairs021
import WhitneyWork.IntervalPairs022
import WhitneyWork.IntervalPairs023
import WhitneyWork.IntervalPairs024
import WhitneyWork.IntervalPairs025
import WhitneyWork.IntervalPairs026
import WhitneyWork.IntervalPairs027
import WhitneyWork.IntervalPairs028
import WhitneyWork.IntervalPairs029
import WhitneyWork.IntervalPairs030
import WhitneyWork.IntervalPairs031
import WhitneyWork.IntervalPairs032
import WhitneyWork.IntervalPairs033
import WhitneyWork.IntervalPairs034
import WhitneyWork.IntervalPairs035
import WhitneyWork.IntervalPairs036
import WhitneyWork.IntervalPairs037
import WhitneyWork.IntervalPairs038
import WhitneyWork.IntervalPairs039
import WhitneyWork.IntervalPairs040
import WhitneyWork.IntervalPairs041
import WhitneyWork.IntervalPairs042
import WhitneyWork.IntervalPairs043
open scoped ENNReal
noncomputable section
namespace Whitney.Maximum.Lower
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem line_0 : Data.Span sample.Cover 0 1 := by
  apply Data.Span.one
  exact Data.toCover sample 0 7910 (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join pair_0_0 pair_0_192) (Data.Span.join pair_0_384 (Data.Span.join pair_0_576 pair_0_768))) (Data.Span.join (Data.Span.join pair_0_960 pair_0_1152) (Data.Span.join pair_0_1344 (Data.Span.join pair_0_1536 pair_0_1728)))) (Data.Span.join (Data.Span.join (Data.Span.join pair_0_1920 pair_0_2112) (Data.Span.join pair_0_2304 (Data.Span.join pair_0_2496 pair_0_2688))) (Data.Span.join (Data.Span.join pair_0_2880 (Data.Span.join pair_0_3072 pair_0_3264)) (Data.Span.join pair_0_3456 (Data.Span.join pair_0_3648 pair_0_3840))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join pair_0_4032 pair_0_4224) (Data.Span.join pair_0_4416 (Data.Span.join pair_0_4608 pair_0_4800))) (Data.Span.join (Data.Span.join pair_0_4992 pair_0_5184) (Data.Span.join pair_0_5376 (Data.Span.join pair_0_5568 pair_0_5760)))) (Data.Span.join (Data.Span.join (Data.Span.join pair_0_5952 pair_0_6144) (Data.Span.join pair_0_6336 (Data.Span.join pair_0_6528 pair_0_6720))) (Data.Span.join (Data.Span.join pair_0_6912 (Data.Span.join pair_0_7104 pair_0_7296)) (Data.Span.join pair_0_7488 (Data.Span.join pair_0_7680 pair_0_7872)))))) (by decide +kernel)
theorem line_1 : Data.Span sample.Cover 1 2 := by
  apply Data.Span.one
  exact Data.toCover sample 1 7397 (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join pair_1_1 pair_1_193) (Data.Span.join pair_1_385 pair_1_577)) (Data.Span.join (Data.Span.join pair_1_769 pair_1_961) (Data.Span.join pair_1_1153 (Data.Span.join pair_1_1345 pair_1_1537)))) (Data.Span.join (Data.Span.join (Data.Span.join pair_1_1729 pair_1_1921) (Data.Span.join pair_1_2113 (Data.Span.join pair_1_2305 pair_1_2497))) (Data.Span.join (Data.Span.join pair_1_2689 pair_1_2881) (Data.Span.join pair_1_3073 (Data.Span.join pair_1_3265 pair_1_3457))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join pair_1_3649 pair_1_3841) (Data.Span.join pair_1_4033 (Data.Span.join pair_1_4225 pair_1_4417))) (Data.Span.join (Data.Span.join pair_1_4609 pair_1_4801) (Data.Span.join pair_1_4993 (Data.Span.join pair_1_5185 pair_1_5377)))) (Data.Span.join (Data.Span.join (Data.Span.join pair_1_5569 pair_1_5761) (Data.Span.join pair_1_5953 (Data.Span.join pair_1_6145 pair_1_6337))) (Data.Span.join (Data.Span.join pair_1_6529 pair_1_6721) (Data.Span.join pair_1_6913 (Data.Span.join pair_1_7105 pair_1_7297)))))) (by decide +kernel)
theorem line_2 : Data.Span sample.Cover 2 3 := by
  apply Data.Span.one
  exact Data.toCover sample 2 5115 (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join pair_2_2 (Data.Span.join pair_2_194 pair_2_386)) (Data.Span.join pair_2_578 (Data.Span.join pair_2_770 pair_2_962))) (Data.Span.join (Data.Span.join pair_2_1154 (Data.Span.join pair_2_1346 pair_2_1538)) (Data.Span.join (Data.Span.join pair_2_1730 pair_2_1922) (Data.Span.join pair_2_2114 pair_2_2306)))) (Data.Span.join (Data.Span.join (Data.Span.join pair_2_2498 (Data.Span.join pair_2_2690 pair_2_2882)) (Data.Span.join (Data.Span.join pair_2_3074 pair_2_3266) (Data.Span.join pair_2_3458 pair_2_3650))) (Data.Span.join (Data.Span.join pair_2_3842 (Data.Span.join pair_2_4034 pair_2_4226)) (Data.Span.join (Data.Span.join pair_2_4418 pair_2_4610) (Data.Span.join pair_2_4802 pair_2_4994))))) (by decide +kernel)
theorem line_3 : Data.Span sample.Cover 3 4 := by
  apply Data.Span.one
  exact Data.toCover sample 3 3168 (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join pair_3_3 pair_3_195) (Data.Span.join pair_3_387 pair_3_579)) (Data.Span.join (Data.Span.join pair_3_771 pair_3_963) (Data.Span.join pair_3_1155 pair_3_1347))) (Data.Span.join (Data.Span.join (Data.Span.join pair_3_1539 pair_3_1731) (Data.Span.join pair_3_1923 pair_3_2115)) (Data.Span.join (Data.Span.join pair_3_2307 pair_3_2499) (Data.Span.join pair_3_2691 (Data.Span.join pair_3_2883 pair_3_3075))))) (by decide +kernel)
theorem line_4 : Data.Span sample.Cover 4 5 := by
  apply Data.Span.one
  exact Data.toCover sample 4 2909 (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join pair_4_4 pair_4_196) (Data.Span.join pair_4_388 pair_4_580)) (Data.Span.join (Data.Span.join pair_4_772 pair_4_964) (Data.Span.join pair_4_1156 pair_4_1348))) (Data.Span.join (Data.Span.join (Data.Span.join pair_4_1540 pair_4_1732) (Data.Span.join pair_4_1924 pair_4_2116)) (Data.Span.join (Data.Span.join pair_4_2308 pair_4_2500) (Data.Span.join pair_4_2692 pair_4_2884)))) (by decide +kernel)
theorem line_5 : Data.Span sample.Cover 5 6 := by
  apply Data.Span.one
  exact Data.toCover sample 5 2081 (Data.Span.join (Data.Span.join (Data.Span.join pair_5_5 pair_5_197) (Data.Span.join pair_5_389 (Data.Span.join pair_5_581 pair_5_773))) (Data.Span.join (Data.Span.join pair_5_965 (Data.Span.join pair_5_1157 pair_5_1349)) (Data.Span.join pair_5_1541 (Data.Span.join pair_5_1733 pair_5_1925)))) (by decide +kernel)
theorem line_6 : Data.Span sample.Cover 6 7 := by
  apply Data.Span.one
  exact Data.toCover sample 6 2041 (Data.Span.join (Data.Span.join (Data.Span.join pair_6_6 pair_6_198) (Data.Span.join pair_6_390 (Data.Span.join pair_6_582 pair_6_774))) (Data.Span.join (Data.Span.join pair_6_966 (Data.Span.join pair_6_1158 pair_6_1350)) (Data.Span.join pair_6_1542 (Data.Span.join pair_6_1734 pair_6_1926)))) (by decide +kernel)
theorem line_7 : Data.Span sample.Cover 7 8 := by
  apply Data.Span.one
  exact Data.toCover sample 7 2010 (Data.Span.join (Data.Span.join (Data.Span.join pair_7_7 pair_7_199) (Data.Span.join pair_7_391 (Data.Span.join pair_7_583 pair_7_775))) (Data.Span.join (Data.Span.join pair_7_967 (Data.Span.join pair_7_1159 pair_7_1351)) (Data.Span.join pair_7_1543 (Data.Span.join pair_7_1735 pair_7_1927)))) (by decide +kernel)
theorem line_8 : Data.Span sample.Cover 8 9 := by
  apply Data.Span.one
  exact Data.toCover sample 8 1960 (Data.Span.join (Data.Span.join (Data.Span.join pair_8_8 pair_8_200) (Data.Span.join pair_8_392 (Data.Span.join pair_8_584 pair_8_776))) (Data.Span.join (Data.Span.join pair_8_968 (Data.Span.join pair_8_1160 pair_8_1352)) (Data.Span.join pair_8_1544 (Data.Span.join pair_8_1736 pair_8_1928)))) (by decide +kernel)
theorem line_9 : Data.Span sample.Cover 9 10 := by
  apply Data.Span.one
  exact Data.toCover sample 9 1927 (Data.Span.join (Data.Span.join (Data.Span.join pair_9_9 pair_9_201) (Data.Span.join pair_9_393 (Data.Span.join pair_9_585 pair_9_777))) (Data.Span.join (Data.Span.join pair_9_969 pair_9_1161) (Data.Span.join pair_9_1353 (Data.Span.join pair_9_1545 pair_9_1737)))) (by decide +kernel)
theorem line_10 : Data.Span sample.Cover 10 11 := by
  apply Data.Span.one
  exact Data.toCover sample 10 1798 (Data.Span.join (Data.Span.join (Data.Span.join pair_10_10 pair_10_202) (Data.Span.join pair_10_394 (Data.Span.join pair_10_586 pair_10_778))) (Data.Span.join (Data.Span.join pair_10_970 pair_10_1162) (Data.Span.join pair_10_1354 (Data.Span.join pair_10_1546 pair_10_1738)))) (by decide +kernel)
theorem line_11 : Data.Span sample.Cover 11 12 := by
  apply Data.Span.one
  exact Data.toCover sample 11 1792 (Data.Span.join (Data.Span.join (Data.Span.join pair_11_11 pair_11_203) (Data.Span.join pair_11_395 (Data.Span.join pair_11_587 pair_11_779))) (Data.Span.join (Data.Span.join pair_11_971 pair_11_1163) (Data.Span.join pair_11_1355 (Data.Span.join pair_11_1547 pair_11_1739)))) (by decide +kernel)
theorem line_12 : Data.Span sample.Cover 12 13 := by
  apply Data.Span.one
  exact Data.toCover sample 12 1772 (Data.Span.join (Data.Span.join (Data.Span.join pair_12_12 pair_12_204) (Data.Span.join pair_12_396 (Data.Span.join pair_12_588 pair_12_780))) (Data.Span.join (Data.Span.join pair_12_972 pair_12_1164) (Data.Span.join pair_12_1356 (Data.Span.join pair_12_1548 pair_12_1740)))) (by decide +kernel)
theorem line_13 : Data.Span sample.Cover 13 14 := by
  apply Data.Span.one
  exact Data.toCover sample 13 1747 (Data.Span.join (Data.Span.join (Data.Span.join pair_13_13 pair_13_205) (Data.Span.join pair_13_397 (Data.Span.join pair_13_589 pair_13_781))) (Data.Span.join (Data.Span.join pair_13_973 pair_13_1165) (Data.Span.join pair_13_1357 (Data.Span.join pair_13_1549 pair_13_1741)))) (by decide +kernel)
theorem line_14 : Data.Span sample.Cover 14 15 := by
  apply Data.Span.one
  exact Data.toCover sample 14 1728 (Data.Span.join (Data.Span.join (Data.Span.join pair_14_14 pair_14_206) (Data.Span.join pair_14_398 pair_14_590)) (Data.Span.join (Data.Span.join pair_14_782 pair_14_974) (Data.Span.join pair_14_1166 (Data.Span.join pair_14_1358 pair_14_1550)))) (by decide +kernel)
theorem line_15 : Data.Span sample.Cover 15 16 := by
  apply Data.Span.one
  exact Data.toCover sample 15 1690 (Data.Span.join (Data.Span.join (Data.Span.join pair_15_15 pair_15_207) (Data.Span.join pair_15_399 pair_15_591)) (Data.Span.join (Data.Span.join pair_15_783 pair_15_975) (Data.Span.join pair_15_1167 (Data.Span.join pair_15_1359 pair_15_1551)))) (by decide +kernel)
theorem line_16 : Data.Span sample.Cover 16 17 := by
  apply Data.Span.one
  exact Data.toCover sample 16 1665 (Data.Span.join (Data.Span.join (Data.Span.join pair_16_16 pair_16_208) (Data.Span.join pair_16_400 pair_16_592)) (Data.Span.join (Data.Span.join pair_16_784 pair_16_976) (Data.Span.join pair_16_1168 (Data.Span.join pair_16_1360 pair_16_1552)))) (by decide +kernel)
theorem line_17 : Data.Span sample.Cover 17 18 := by
  apply Data.Span.one
  exact Data.toCover sample 17 1539 (Data.Span.join (Data.Span.join (Data.Span.join pair_17_17 pair_17_209) (Data.Span.join pair_17_401 pair_17_593)) (Data.Span.join (Data.Span.join pair_17_785 pair_17_977) (Data.Span.join pair_17_1169 pair_17_1361))) (by decide +kernel)
theorem line_18 : Data.Span sample.Cover 18 19 := by
  apply Data.Span.one
  exact Data.toCover sample 18 1536 (Data.Span.join (Data.Span.join (Data.Span.join pair_18_18 pair_18_210) (Data.Span.join pair_18_402 pair_18_594)) (Data.Span.join (Data.Span.join pair_18_786 pair_18_978) (Data.Span.join pair_18_1170 pair_18_1362))) (by decide +kernel)
theorem line_19 : Data.Span sample.Cover 19 20 := by
  apply Data.Span.one
  exact Data.toCover sample 19 1525 (Data.Span.join (Data.Span.join (Data.Span.join pair_19_19 pair_19_211) (Data.Span.join pair_19_403 pair_19_595)) (Data.Span.join (Data.Span.join pair_19_787 pair_19_979) (Data.Span.join pair_19_1171 pair_19_1363))) (by decide +kernel)
theorem line_20 : Data.Span sample.Cover 20 21 := by
  apply Data.Span.one
  exact Data.toCover sample 20 1523 (Data.Span.join (Data.Span.join (Data.Span.join pair_20_20 pair_20_212) (Data.Span.join pair_20_404 pair_20_596)) (Data.Span.join (Data.Span.join pair_20_788 pair_20_980) (Data.Span.join pair_20_1172 pair_20_1364))) (by decide +kernel)
theorem line_21 : Data.Span sample.Cover 21 22 := by
  apply Data.Span.one
  exact Data.toCover sample 21 1496 (Data.Span.join (Data.Span.join (Data.Span.join pair_21_21 pair_21_213) (Data.Span.join pair_21_405 pair_21_597)) (Data.Span.join (Data.Span.join pair_21_789 pair_21_981) (Data.Span.join pair_21_1173 pair_21_1365))) (by decide +kernel)
theorem line_22 : Data.Span sample.Cover 22 23 := by
  apply Data.Span.one
  exact Data.toCover sample 22 1462 (Data.Span.join (Data.Span.join (Data.Span.join pair_22_22 pair_22_214) (Data.Span.join pair_22_406 pair_22_598)) (Data.Span.join (Data.Span.join pair_22_790 pair_22_982) (Data.Span.join pair_22_1174 pair_22_1366))) (by decide +kernel)
theorem line_23 : Data.Span sample.Cover 23 24 := by
  apply Data.Span.one
  exact Data.toCover sample 23 1446 (Data.Span.join (Data.Span.join (Data.Span.join pair_23_23 pair_23_215) (Data.Span.join pair_23_407 pair_23_599)) (Data.Span.join (Data.Span.join pair_23_791 pair_23_983) (Data.Span.join pair_23_1175 pair_23_1367))) (by decide +kernel)
theorem line_24 : Data.Span sample.Cover 24 25 := by
  apply Data.Span.one
  exact Data.toCover sample 24 1435 (Data.Span.join (Data.Span.join (Data.Span.join pair_24_24 pair_24_216) (Data.Span.join pair_24_408 pair_24_600)) (Data.Span.join (Data.Span.join pair_24_792 pair_24_984) (Data.Span.join pair_24_1176 pair_24_1368))) (by decide +kernel)
theorem line_25 : Data.Span sample.Cover 25 26 := by
  apply Data.Span.one
  exact Data.toCover sample 25 1432 (Data.Span.join (Data.Span.join (Data.Span.join pair_25_25 pair_25_217) (Data.Span.join pair_25_409 pair_25_601)) (Data.Span.join (Data.Span.join pair_25_793 pair_25_985) (Data.Span.join pair_25_1177 pair_25_1369))) (by decide +kernel)
theorem line_26 : Data.Span sample.Cover 26 27 := by
  apply Data.Span.one
  exact Data.toCover sample 26 1428 (Data.Span.join (Data.Span.join (Data.Span.join pair_26_26 pair_26_218) (Data.Span.join pair_26_410 pair_26_602)) (Data.Span.join (Data.Span.join pair_26_794 pair_26_986) (Data.Span.join pair_26_1178 pair_26_1370))) (by decide +kernel)
theorem line_27 : Data.Span sample.Cover 27 28 := by
  apply Data.Span.one
  exact Data.toCover sample 27 1395 (Data.Span.join (Data.Span.join (Data.Span.join pair_27_27 pair_27_219) (Data.Span.join pair_27_411 pair_27_603)) (Data.Span.join (Data.Span.join pair_27_795 pair_27_987) (Data.Span.join pair_27_1179 pair_27_1371))) (by decide +kernel)
theorem line_28 : Data.Span sample.Cover 28 29 := by
  apply Data.Span.one
  exact Data.toCover sample 28 1389 (Data.Span.join (Data.Span.join (Data.Span.join pair_28_28 pair_28_220) (Data.Span.join pair_28_412 pair_28_604)) (Data.Span.join (Data.Span.join pair_28_796 pair_28_988) (Data.Span.join pair_28_1180 pair_28_1372))) (by decide +kernel)
theorem line_29 : Data.Span sample.Cover 29 30 := by
  apply Data.Span.one
  exact Data.toCover sample 29 1359 (Data.Span.join (Data.Span.join pair_29_29 (Data.Span.join pair_29_221 pair_29_413)) (Data.Span.join (Data.Span.join pair_29_605 pair_29_797) (Data.Span.join pair_29_989 pair_29_1181))) (by decide +kernel)
theorem line_30 : Data.Span sample.Cover 30 31 := by
  apply Data.Span.one
  exact Data.toCover sample 30 1345 (Data.Span.join (Data.Span.join pair_30_30 (Data.Span.join pair_30_222 pair_30_414)) (Data.Span.join (Data.Span.join pair_30_606 pair_30_798) (Data.Span.join pair_30_990 pair_30_1182))) (by decide +kernel)
theorem line_31 : Data.Span sample.Cover 31 32 := by
  apply Data.Span.one
  exact Data.toCover sample 31 1339 (Data.Span.join (Data.Span.join pair_31_31 (Data.Span.join pair_31_223 pair_31_415)) (Data.Span.join (Data.Span.join pair_31_607 pair_31_799) (Data.Span.join pair_31_991 pair_31_1183))) (by decide +kernel)
theorem line_32 : Data.Span sample.Cover 32 33 := by
  apply Data.Span.one
  exact Data.toCover sample 32 1339 (Data.Span.join (Data.Span.join pair_32_32 (Data.Span.join pair_32_224 pair_32_416)) (Data.Span.join (Data.Span.join pair_32_608 pair_32_800) (Data.Span.join pair_32_992 pair_32_1184))) (by decide +kernel)
theorem line_33 : Data.Span sample.Cover 33 34 := by
  apply Data.Span.one
  exact Data.toCover sample 33 1333 (Data.Span.join (Data.Span.join pair_33_33 (Data.Span.join pair_33_225 pair_33_417)) (Data.Span.join (Data.Span.join pair_33_609 pair_33_801) (Data.Span.join pair_33_993 pair_33_1185))) (by decide +kernel)
theorem line_34 : Data.Span sample.Cover 34 35 := by
  apply Data.Span.one
  exact Data.toCover sample 34 1331 (Data.Span.join (Data.Span.join pair_34_34 (Data.Span.join pair_34_226 pair_34_418)) (Data.Span.join (Data.Span.join pair_34_610 pair_34_802) (Data.Span.join pair_34_994 pair_34_1186))) (by decide +kernel)
theorem line_35 : Data.Span sample.Cover 35 36 := by
  apply Data.Span.one
  exact Data.toCover sample 35 1326 (Data.Span.join (Data.Span.join pair_35_35 (Data.Span.join pair_35_227 pair_35_419)) (Data.Span.join (Data.Span.join pair_35_611 pair_35_803) (Data.Span.join pair_35_995 pair_35_1187))) (by decide +kernel)
theorem line_36 : Data.Span sample.Cover 36 37 := by
  apply Data.Span.one
  exact Data.toCover sample 36 1307 (Data.Span.join (Data.Span.join pair_36_36 (Data.Span.join pair_36_228 pair_36_420)) (Data.Span.join (Data.Span.join pair_36_612 pair_36_804) (Data.Span.join pair_36_996 pair_36_1188))) (by decide +kernel)
theorem line_37 : Data.Span sample.Cover 37 38 := by
  apply Data.Span.one
  exact Data.toCover sample 37 1305 (Data.Span.join (Data.Span.join pair_37_37 (Data.Span.join pair_37_229 pair_37_421)) (Data.Span.join (Data.Span.join pair_37_613 pair_37_805) (Data.Span.join pair_37_997 pair_37_1189))) (by decide +kernel)
theorem line_38 : Data.Span sample.Cover 38 39 := by
  apply Data.Span.one
  exact Data.toCover sample 38 1292 (Data.Span.join (Data.Span.join pair_38_38 (Data.Span.join pair_38_230 pair_38_422)) (Data.Span.join (Data.Span.join pair_38_614 pair_38_806) (Data.Span.join pair_38_998 pair_38_1190))) (by decide +kernel)
theorem line_39 : Data.Span sample.Cover 39 40 := by
  apply Data.Span.one
  exact Data.toCover sample 39 1286 (Data.Span.join (Data.Span.join pair_39_39 (Data.Span.join pair_39_231 pair_39_423)) (Data.Span.join (Data.Span.join pair_39_615 pair_39_807) (Data.Span.join pair_39_999 pair_39_1191))) (by decide +kernel)
theorem line_40 : Data.Span sample.Cover 40 41 := by
  apply Data.Span.one
  exact Data.toCover sample 40 1269 (Data.Span.join (Data.Span.join pair_40_40 (Data.Span.join pair_40_232 pair_40_424)) (Data.Span.join (Data.Span.join pair_40_616 pair_40_808) (Data.Span.join pair_40_1000 pair_40_1192))) (by decide +kernel)
theorem line_41 : Data.Span sample.Cover 41 42 := by
  apply Data.Span.one
  exact Data.toCover sample 41 1256 (Data.Span.join (Data.Span.join pair_41_41 (Data.Span.join pair_41_233 pair_41_425)) (Data.Span.join (Data.Span.join pair_41_617 pair_41_809) (Data.Span.join pair_41_1001 pair_41_1193))) (by decide +kernel)
theorem line_42 : Data.Span sample.Cover 42 43 := by
  apply Data.Span.one
  exact Data.toCover sample 42 1256 (Data.Span.join (Data.Span.join pair_42_42 (Data.Span.join pair_42_234 pair_42_426)) (Data.Span.join (Data.Span.join pair_42_618 pair_42_810) (Data.Span.join pair_42_1002 pair_42_1194))) (by decide +kernel)
theorem line_43 : Data.Span sample.Cover 43 44 := by
  apply Data.Span.one
  exact Data.toCover sample 43 1254 (Data.Span.join (Data.Span.join pair_43_43 (Data.Span.join pair_43_235 pair_43_427)) (Data.Span.join (Data.Span.join pair_43_619 pair_43_811) (Data.Span.join pair_43_1003 pair_43_1195))) (by decide +kernel)
theorem line_44 : Data.Span sample.Cover 44 45 := by
  apply Data.Span.one
  exact Data.toCover sample 44 1252 (Data.Span.join (Data.Span.join pair_44_44 (Data.Span.join pair_44_236 pair_44_428)) (Data.Span.join (Data.Span.join pair_44_620 pair_44_812) (Data.Span.join pair_44_1004 pair_44_1196))) (by decide +kernel)
theorem line_45 : Data.Span sample.Cover 45 46 := by
  apply Data.Span.one
  exact Data.toCover sample 45 1252 (Data.Span.join (Data.Span.join pair_45_45 (Data.Span.join pair_45_237 pair_45_429)) (Data.Span.join (Data.Span.join pair_45_621 pair_45_813) (Data.Span.join pair_45_1005 pair_45_1197))) (by decide +kernel)
theorem line_46 : Data.Span sample.Cover 46 47 := by
  apply Data.Span.one
  exact Data.toCover sample 46 1246 (Data.Span.join (Data.Span.join pair_46_46 (Data.Span.join pair_46_238 pair_46_430)) (Data.Span.join (Data.Span.join pair_46_622 pair_46_814) (Data.Span.join pair_46_1006 pair_46_1198))) (by decide +kernel)
theorem line_47 : Data.Span sample.Cover 47 48 := by
  apply Data.Span.one
  exact Data.toCover sample 47 1243 (Data.Span.join (Data.Span.join pair_47_47 (Data.Span.join pair_47_239 pair_47_431)) (Data.Span.join (Data.Span.join pair_47_623 pair_47_815) (Data.Span.join pair_47_1007 pair_47_1199))) (by decide +kernel)
theorem line_48 : Data.Span sample.Cover 48 49 := by
  apply Data.Span.one
  exact Data.toCover sample 48 1240 (Data.Span.join (Data.Span.join pair_48_48 (Data.Span.join pair_48_240 pair_48_432)) (Data.Span.join (Data.Span.join pair_48_624 pair_48_816) (Data.Span.join pair_48_1008 pair_48_1200))) (by decide +kernel)
theorem line_49 : Data.Span sample.Cover 49 50 := by
  apply Data.Span.one
  exact Data.toCover sample 49 1240 (Data.Span.join (Data.Span.join pair_49_49 (Data.Span.join pair_49_241 pair_49_433)) (Data.Span.join (Data.Span.join pair_49_625 pair_49_817) (Data.Span.join pair_49_1009 pair_49_1201))) (by decide +kernel)
theorem line_50 : Data.Span sample.Cover 50 51 := by
  apply Data.Span.one
  exact Data.toCover sample 50 1226 (Data.Span.join (Data.Span.join pair_50_50 (Data.Span.join pair_50_242 pair_50_434)) (Data.Span.join (Data.Span.join pair_50_626 pair_50_818) (Data.Span.join pair_50_1010 pair_50_1202))) (by decide +kernel)
theorem line_51 : Data.Span sample.Cover 51 52 := by
  apply Data.Span.one
  exact Data.toCover sample 51 1188 (Data.Span.join (Data.Span.join pair_51_51 (Data.Span.join pair_51_243 pair_51_435)) (Data.Span.join pair_51_627 (Data.Span.join pair_51_819 pair_51_1011))) (by decide +kernel)
theorem line_52 : Data.Span sample.Cover 52 53 := by
  apply Data.Span.one
  exact Data.toCover sample 52 1180 (Data.Span.join (Data.Span.join pair_52_52 (Data.Span.join pair_52_244 pair_52_436)) (Data.Span.join pair_52_628 (Data.Span.join pair_52_820 pair_52_1012))) (by decide +kernel)
theorem line_53 : Data.Span sample.Cover 53 54 := by
  apply Data.Span.one
  exact Data.toCover sample 53 1180 (Data.Span.join (Data.Span.join pair_53_53 (Data.Span.join pair_53_245 pair_53_437)) (Data.Span.join pair_53_629 (Data.Span.join pair_53_821 pair_53_1013))) (by decide +kernel)
theorem line_54 : Data.Span sample.Cover 54 55 := by
  apply Data.Span.one
  exact Data.toCover sample 54 1176 (Data.Span.join (Data.Span.join pair_54_54 (Data.Span.join pair_54_246 pair_54_438)) (Data.Span.join pair_54_630 (Data.Span.join pair_54_822 pair_54_1014))) (by decide +kernel)
theorem line_55 : Data.Span sample.Cover 55 56 := by
  apply Data.Span.one
  exact Data.toCover sample 55 1169 (Data.Span.join (Data.Span.join pair_55_55 (Data.Span.join pair_55_247 pair_55_439)) (Data.Span.join pair_55_631 (Data.Span.join pair_55_823 pair_55_1015))) (by decide +kernel)
theorem line_56 : Data.Span sample.Cover 56 57 := by
  apply Data.Span.one
  exact Data.toCover sample 56 1154 (Data.Span.join (Data.Span.join pair_56_56 (Data.Span.join pair_56_248 pair_56_440)) (Data.Span.join pair_56_632 (Data.Span.join pair_56_824 pair_56_1016))) (by decide +kernel)
theorem line_57 : Data.Span sample.Cover 57 58 := by
  apply Data.Span.one
  exact Data.toCover sample 57 1154 (Data.Span.join (Data.Span.join pair_57_57 (Data.Span.join pair_57_249 pair_57_441)) (Data.Span.join pair_57_633 (Data.Span.join pair_57_825 pair_57_1017))) (by decide +kernel)
theorem line_58 : Data.Span sample.Cover 58 59 := by
  apply Data.Span.one
  exact Data.toCover sample 58 1148 (Data.Span.join (Data.Span.join pair_58_58 (Data.Span.join pair_58_250 pair_58_442)) (Data.Span.join pair_58_634 (Data.Span.join pair_58_826 pair_58_1018))) (by decide +kernel)
theorem line_59 : Data.Span sample.Cover 59 60 := by
  apply Data.Span.one
  exact Data.toCover sample 59 1127 (Data.Span.join (Data.Span.join pair_59_59 (Data.Span.join pair_59_251 pair_59_443)) (Data.Span.join pair_59_635 (Data.Span.join pair_59_827 pair_59_1019))) (by decide +kernel)
theorem line_60 : Data.Span sample.Cover 60 61 := by
  apply Data.Span.one
  exact Data.toCover sample 60 1119 (Data.Span.join (Data.Span.join pair_60_60 (Data.Span.join pair_60_252 pair_60_444)) (Data.Span.join pair_60_636 (Data.Span.join pair_60_828 pair_60_1020))) (by decide +kernel)
theorem line_61 : Data.Span sample.Cover 61 62 := by
  apply Data.Span.one
  exact Data.toCover sample 61 1117 (Data.Span.join (Data.Span.join pair_61_61 (Data.Span.join pair_61_253 pair_61_445)) (Data.Span.join pair_61_637 (Data.Span.join pair_61_829 pair_61_1021))) (by decide +kernel)
theorem line_62 : Data.Span sample.Cover 62 63 := by
  apply Data.Span.one
  exact Data.toCover sample 62 1112 (Data.Span.join (Data.Span.join pair_62_62 (Data.Span.join pair_62_254 pair_62_446)) (Data.Span.join pair_62_638 (Data.Span.join pair_62_830 pair_62_1022))) (by decide +kernel)
theorem line_63 : Data.Span sample.Cover 63 64 := by
  apply Data.Span.one
  exact Data.toCover sample 63 1092 (Data.Span.join (Data.Span.join pair_63_63 (Data.Span.join pair_63_255 pair_63_447)) (Data.Span.join pair_63_639 (Data.Span.join pair_63_831 pair_63_1023))) (by decide +kernel)
theorem line_64 : Data.Span sample.Cover 64 65 := by
  apply Data.Span.one
  exact Data.toCover sample 64 1089 (Data.Span.join (Data.Span.join pair_64_64 (Data.Span.join pair_64_256 pair_64_448)) (Data.Span.join pair_64_640 (Data.Span.join pair_64_832 pair_64_1024))) (by decide +kernel)
theorem line_65 : Data.Span sample.Cover 65 66 := by
  apply Data.Span.one
  exact Data.toCover sample 65 1078 (Data.Span.join (Data.Span.join pair_65_65 (Data.Span.join pair_65_257 pair_65_449)) (Data.Span.join pair_65_641 (Data.Span.join pair_65_833 pair_65_1025))) (by decide +kernel)
theorem line_66 : Data.Span sample.Cover 66 67 := by
  apply Data.Span.one
  exact Data.toCover sample 66 1062 (Data.Span.join (Data.Span.join pair_66_66 (Data.Span.join pair_66_258 pair_66_450)) (Data.Span.join pair_66_642 (Data.Span.join pair_66_834 pair_66_1026))) (by decide +kernel)
theorem line_67 : Data.Span sample.Cover 67 68 := by
  apply Data.Span.one
  exact Data.toCover sample 67 1061 (Data.Span.join (Data.Span.join pair_67_67 (Data.Span.join pair_67_259 pair_67_451)) (Data.Span.join pair_67_643 (Data.Span.join pair_67_835 pair_67_1027))) (by decide +kernel)
theorem line_68 : Data.Span sample.Cover 68 69 := by
  apply Data.Span.one
  exact Data.toCover sample 68 1057 (Data.Span.join (Data.Span.join pair_68_68 (Data.Span.join pair_68_260 pair_68_452)) (Data.Span.join pair_68_644 (Data.Span.join pair_68_836 pair_68_1028))) (by decide +kernel)
theorem line_69 : Data.Span sample.Cover 69 70 := by
  apply Data.Span.one
  exact Data.toCover sample 69 1055 (Data.Span.join (Data.Span.join pair_69_69 (Data.Span.join pair_69_261 pair_69_453)) (Data.Span.join pair_69_645 (Data.Span.join pair_69_837 pair_69_1029))) (by decide +kernel)
theorem line_70 : Data.Span sample.Cover 70 71 := by
  apply Data.Span.one
  exact Data.toCover sample 70 1051 (Data.Span.join (Data.Span.join pair_70_70 (Data.Span.join pair_70_262 pair_70_454)) (Data.Span.join pair_70_646 (Data.Span.join pair_70_838 pair_70_1030))) (by decide +kernel)
theorem line_71 : Data.Span sample.Cover 71 72 := by
  apply Data.Span.one
  exact Data.toCover sample 71 1042 (Data.Span.join (Data.Span.join pair_71_71 (Data.Span.join pair_71_263 pair_71_455)) (Data.Span.join pair_71_647 (Data.Span.join pair_71_839 pair_71_1031))) (by decide +kernel)
theorem line_72 : Data.Span sample.Cover 72 73 := by
  apply Data.Span.one
  exact Data.toCover sample 72 1022 (Data.Span.join (Data.Span.join pair_72_72 pair_72_264) (Data.Span.join pair_72_456 (Data.Span.join pair_72_648 pair_72_840))) (by decide +kernel)
theorem line_73 : Data.Span sample.Cover 73 74 := by
  apply Data.Span.one
  exact Data.toCover sample 73 1022 (Data.Span.join (Data.Span.join pair_73_73 pair_73_265) (Data.Span.join pair_73_457 (Data.Span.join pair_73_649 pair_73_841))) (by decide +kernel)
theorem line_74 : Data.Span sample.Cover 74 75 := by
  apply Data.Span.one
  exact Data.toCover sample 74 1018 (Data.Span.join (Data.Span.join pair_74_74 pair_74_266) (Data.Span.join pair_74_458 (Data.Span.join pair_74_650 pair_74_842))) (by decide +kernel)
theorem line_75 : Data.Span sample.Cover 75 76 := by
  apply Data.Span.one
  exact Data.toCover sample 75 1004 (Data.Span.join (Data.Span.join pair_75_75 pair_75_267) (Data.Span.join pair_75_459 (Data.Span.join pair_75_651 pair_75_843))) (by decide +kernel)
theorem line_76 : Data.Span sample.Cover 76 77 := by
  apply Data.Span.one
  exact Data.toCover sample 76 981 (Data.Span.join (Data.Span.join pair_76_76 pair_76_268) (Data.Span.join pair_76_460 (Data.Span.join pair_76_652 pair_76_844))) (by decide +kernel)
theorem line_77 : Data.Span sample.Cover 77 78 := by
  apply Data.Span.one
  exact Data.toCover sample 77 975 (Data.Span.join (Data.Span.join pair_77_77 pair_77_269) (Data.Span.join pair_77_461 (Data.Span.join pair_77_653 pair_77_845))) (by decide +kernel)
theorem line_78 : Data.Span sample.Cover 78 79 := by
  apply Data.Span.one
  exact Data.toCover sample 78 972 (Data.Span.join (Data.Span.join pair_78_78 pair_78_270) (Data.Span.join pair_78_462 (Data.Span.join pair_78_654 pair_78_846))) (by decide +kernel)
theorem line_79 : Data.Span sample.Cover 79 80 := by
  apply Data.Span.one
  exact Data.toCover sample 79 971 (Data.Span.join (Data.Span.join pair_79_79 pair_79_271) (Data.Span.join pair_79_463 (Data.Span.join pair_79_655 pair_79_847))) (by decide +kernel)
theorem line_80 : Data.Span sample.Cover 80 81 := by
  apply Data.Span.one
  exact Data.toCover sample 80 968 (Data.Span.join (Data.Span.join pair_80_80 pair_80_272) (Data.Span.join pair_80_464 (Data.Span.join pair_80_656 pair_80_848))) (by decide +kernel)
theorem line_81 : Data.Span sample.Cover 81 82 := by
  apply Data.Span.one
  exact Data.toCover sample 81 966 (Data.Span.join (Data.Span.join pair_81_81 pair_81_273) (Data.Span.join pair_81_465 (Data.Span.join pair_81_657 pair_81_849))) (by decide +kernel)
theorem line_82 : Data.Span sample.Cover 82 83 := by
  apply Data.Span.one
  exact Data.toCover sample 82 956 (Data.Span.join (Data.Span.join pair_82_82 pair_82_274) (Data.Span.join pair_82_466 (Data.Span.join pair_82_658 pair_82_850))) (by decide +kernel)
theorem line_83 : Data.Span sample.Cover 83 84 := by
  apply Data.Span.one
  exact Data.toCover sample 83 955 (Data.Span.join (Data.Span.join pair_83_83 pair_83_275) (Data.Span.join pair_83_467 (Data.Span.join pair_83_659 pair_83_851))) (by decide +kernel)
theorem line_84 : Data.Span sample.Cover 84 85 := by
  apply Data.Span.one
  exact Data.toCover sample 84 955 (Data.Span.join (Data.Span.join pair_84_84 pair_84_276) (Data.Span.join pair_84_468 (Data.Span.join pair_84_660 pair_84_852))) (by decide +kernel)
theorem line_85 : Data.Span sample.Cover 85 86 := by
  apply Data.Span.one
  exact Data.toCover sample 85 951 (Data.Span.join (Data.Span.join pair_85_85 pair_85_277) (Data.Span.join pair_85_469 (Data.Span.join pair_85_661 pair_85_853))) (by decide +kernel)
theorem line_86 : Data.Span sample.Cover 86 87 := by
  apply Data.Span.one
  exact Data.toCover sample 86 951 (Data.Span.join (Data.Span.join pair_86_86 pair_86_278) (Data.Span.join pair_86_470 (Data.Span.join pair_86_662 pair_86_854))) (by decide +kernel)
theorem line_87 : Data.Span sample.Cover 87 88 := by
  apply Data.Span.one
  exact Data.toCover sample 87 951 (Data.Span.join (Data.Span.join pair_87_87 pair_87_279) (Data.Span.join pair_87_471 (Data.Span.join pair_87_663 pair_87_855))) (by decide +kernel)
theorem line_88 : Data.Span sample.Cover 88 89 := by
  apply Data.Span.one
  exact Data.toCover sample 88 950 (Data.Span.join (Data.Span.join pair_88_88 pair_88_280) (Data.Span.join pair_88_472 (Data.Span.join pair_88_664 pair_88_856))) (by decide +kernel)
theorem line_89 : Data.Span sample.Cover 89 90 := by
  apply Data.Span.one
  exact Data.toCover sample 89 950 (Data.Span.join (Data.Span.join pair_89_89 pair_89_281) (Data.Span.join pair_89_473 (Data.Span.join pair_89_665 pair_89_857))) (by decide +kernel)
theorem line_90 : Data.Span sample.Cover 90 91 := by
  apply Data.Span.one
  exact Data.toCover sample 90 950 (Data.Span.join (Data.Span.join pair_90_90 pair_90_282) (Data.Span.join pair_90_474 (Data.Span.join pair_90_666 pair_90_858))) (by decide +kernel)
theorem line_91 : Data.Span sample.Cover 91 92 := by
  apply Data.Span.one
  exact Data.toCover sample 91 950 (Data.Span.join (Data.Span.join pair_91_91 pair_91_283) (Data.Span.join pair_91_475 (Data.Span.join pair_91_667 pair_91_859))) (by decide +kernel)
theorem line_92 : Data.Span sample.Cover 92 93 := by
  apply Data.Span.one
  exact Data.toCover sample 92 947 (Data.Span.join (Data.Span.join pair_92_92 pair_92_284) (Data.Span.join pair_92_476 (Data.Span.join pair_92_668 pair_92_860))) (by decide +kernel)
theorem line_93 : Data.Span sample.Cover 93 94 := by
  apply Data.Span.one
  exact Data.toCover sample 93 947 (Data.Span.join (Data.Span.join pair_93_93 pair_93_285) (Data.Span.join pair_93_477 (Data.Span.join pair_93_669 pair_93_861))) (by decide +kernel)
theorem line_94 : Data.Span sample.Cover 94 95 := by
  apply Data.Span.one
  exact Data.toCover sample 94 930 (Data.Span.join (Data.Span.join pair_94_94 pair_94_286) (Data.Span.join pair_94_478 (Data.Span.join pair_94_670 pair_94_862))) (by decide +kernel)
theorem line_95 : Data.Span sample.Cover 95 96 := by
  apply Data.Span.one
  exact Data.toCover sample 95 923 (Data.Span.join (Data.Span.join pair_95_95 pair_95_287) (Data.Span.join pair_95_479 (Data.Span.join pair_95_671 pair_95_863))) (by decide +kernel)
theorem line_96 : Data.Span sample.Cover 96 97 := by
  apply Data.Span.one
  exact Data.toCover sample 96 919 (Data.Span.join (Data.Span.join pair_96_96 pair_96_288) (Data.Span.join pair_96_480 (Data.Span.join pair_96_672 pair_96_864))) (by decide +kernel)
theorem line_97 : Data.Span sample.Cover 97 98 := by
  apply Data.Span.one
  exact Data.toCover sample 97 900 (Data.Span.join (Data.Span.join pair_97_97 pair_97_289) (Data.Span.join pair_97_481 (Data.Span.join pair_97_673 pair_97_865))) (by decide +kernel)
theorem line_98 : Data.Span sample.Cover 98 99 := by
  apply Data.Span.one
  exact Data.toCover sample 98 899 (Data.Span.join (Data.Span.join pair_98_98 pair_98_290) (Data.Span.join pair_98_482 (Data.Span.join pair_98_674 pair_98_866))) (by decide +kernel)
theorem line_99 : Data.Span sample.Cover 99 100 := by
  apply Data.Span.one
  exact Data.toCover sample 99 898 (Data.Span.join (Data.Span.join pair_99_99 pair_99_291) (Data.Span.join pair_99_483 (Data.Span.join pair_99_675 pair_99_867))) (by decide +kernel)
theorem line_100 : Data.Span sample.Cover 100 101 := by
  apply Data.Span.one
  exact Data.toCover sample 100 874 (Data.Span.join (Data.Span.join pair_100_100 pair_100_292) (Data.Span.join pair_100_484 (Data.Span.join pair_100_676 pair_100_868))) (by decide +kernel)
theorem line_101 : Data.Span sample.Cover 101 102 := by
  apply Data.Span.one
  exact Data.toCover sample 101 873 (Data.Span.join (Data.Span.join pair_101_101 pair_101_293) (Data.Span.join pair_101_485 (Data.Span.join pair_101_677 pair_101_869))) (by decide +kernel)
theorem line_102 : Data.Span sample.Cover 102 103 := by
  apply Data.Span.one
  exact Data.toCover sample 102 870 (Data.Span.join (Data.Span.join pair_102_102 pair_102_294) (Data.Span.join pair_102_486 pair_102_678)) (by decide +kernel)
theorem line_103 : Data.Span sample.Cover 103 104 := by
  apply Data.Span.one
  exact Data.toCover sample 103 870 (Data.Span.join (Data.Span.join pair_103_103 pair_103_295) (Data.Span.join pair_103_487 pair_103_679)) (by decide +kernel)
theorem line_104 : Data.Span sample.Cover 104 105 := by
  apply Data.Span.one
  exact Data.toCover sample 104 870 (Data.Span.join (Data.Span.join pair_104_104 pair_104_296) (Data.Span.join pair_104_488 pair_104_680)) (by decide +kernel)
theorem line_105 : Data.Span sample.Cover 105 106 := by
  apply Data.Span.one
  exact Data.toCover sample 105 870 (Data.Span.join (Data.Span.join pair_105_105 pair_105_297) (Data.Span.join pair_105_489 pair_105_681)) (by decide +kernel)
theorem line_106 : Data.Span sample.Cover 106 107 := by
  apply Data.Span.one
  exact Data.toCover sample 106 870 (Data.Span.join (Data.Span.join pair_106_106 pair_106_298) (Data.Span.join pair_106_490 pair_106_682)) (by decide +kernel)
theorem line_107 : Data.Span sample.Cover 107 108 := by
  apply Data.Span.one
  exact Data.toCover sample 107 869 (Data.Span.join (Data.Span.join pair_107_107 pair_107_299) (Data.Span.join pair_107_491 pair_107_683)) (by decide +kernel)
theorem line_108 : Data.Span sample.Cover 108 109 := by
  apply Data.Span.one
  exact Data.toCover sample 108 869 (Data.Span.join (Data.Span.join pair_108_108 pair_108_300) (Data.Span.join pair_108_492 pair_108_684)) (by decide +kernel)
theorem line_109 : Data.Span sample.Cover 109 110 := by
  apply Data.Span.one
  exact Data.toCover sample 109 865 (Data.Span.join (Data.Span.join pair_109_109 pair_109_301) (Data.Span.join pair_109_493 pair_109_685)) (by decide +kernel)
theorem line_110 : Data.Span sample.Cover 110 111 := by
  apply Data.Span.one
  exact Data.toCover sample 110 863 (Data.Span.join (Data.Span.join pair_110_110 pair_110_302) (Data.Span.join pair_110_494 pair_110_686)) (by decide +kernel)
theorem line_111 : Data.Span sample.Cover 111 112 := by
  apply Data.Span.one
  exact Data.toCover sample 111 848 (Data.Span.join (Data.Span.join pair_111_111 pair_111_303) (Data.Span.join pair_111_495 pair_111_687)) (by decide +kernel)
theorem line_112 : Data.Span sample.Cover 112 113 := by
  apply Data.Span.one
  exact Data.toCover sample 112 847 (Data.Span.join (Data.Span.join pair_112_112 pair_112_304) (Data.Span.join pair_112_496 pair_112_688)) (by decide +kernel)
theorem line_113 : Data.Span sample.Cover 113 114 := by
  apply Data.Span.one
  exact Data.toCover sample 113 847 (Data.Span.join (Data.Span.join pair_113_113 pair_113_305) (Data.Span.join pair_113_497 pair_113_689)) (by decide +kernel)
theorem line_114 : Data.Span sample.Cover 114 115 := by
  apply Data.Span.one
  exact Data.toCover sample 114 843 (Data.Span.join (Data.Span.join pair_114_114 pair_114_306) (Data.Span.join pair_114_498 pair_114_690)) (by decide +kernel)
theorem line_115 : Data.Span sample.Cover 115 116 := by
  apply Data.Span.one
  exact Data.toCover sample 115 842 (Data.Span.join (Data.Span.join pair_115_115 pair_115_307) (Data.Span.join pair_115_499 pair_115_691)) (by decide +kernel)
theorem line_116 : Data.Span sample.Cover 116 117 := by
  apply Data.Span.one
  exact Data.toCover sample 116 830 (Data.Span.join (Data.Span.join pair_116_116 pair_116_308) (Data.Span.join pair_116_500 pair_116_692)) (by decide +kernel)
theorem line_117 : Data.Span sample.Cover 117 118 := by
  apply Data.Span.one
  exact Data.toCover sample 117 825 (Data.Span.join (Data.Span.join pair_117_117 pair_117_309) (Data.Span.join pair_117_501 pair_117_693)) (by decide +kernel)
theorem line_118 : Data.Span sample.Cover 118 119 := by
  apply Data.Span.one
  exact Data.toCover sample 118 824 (Data.Span.join (Data.Span.join pair_118_118 pair_118_310) (Data.Span.join pair_118_502 pair_118_694)) (by decide +kernel)
theorem line_119 : Data.Span sample.Cover 119 120 := by
  apply Data.Span.one
  exact Data.toCover sample 119 822 (Data.Span.join (Data.Span.join pair_119_119 pair_119_311) (Data.Span.join pair_119_503 pair_119_695)) (by decide +kernel)
theorem line_120 : Data.Span sample.Cover 120 121 := by
  apply Data.Span.one
  exact Data.toCover sample 120 821 (Data.Span.join (Data.Span.join pair_120_120 pair_120_312) (Data.Span.join pair_120_504 pair_120_696)) (by decide +kernel)
theorem line_121 : Data.Span sample.Cover 121 122 := by
  apply Data.Span.one
  exact Data.toCover sample 121 814 (Data.Span.join (Data.Span.join pair_121_121 pair_121_313) (Data.Span.join pair_121_505 pair_121_697)) (by decide +kernel)
theorem line_122 : Data.Span sample.Cover 122 123 := by
  apply Data.Span.one
  exact Data.toCover sample 122 814 (Data.Span.join (Data.Span.join pair_122_122 pair_122_314) (Data.Span.join pair_122_506 pair_122_698)) (by decide +kernel)
theorem line_123 : Data.Span sample.Cover 123 124 := by
  apply Data.Span.one
  exact Data.toCover sample 123 811 (Data.Span.join (Data.Span.join pair_123_123 pair_123_315) (Data.Span.join pair_123_507 pair_123_699)) (by decide +kernel)
theorem line_124 : Data.Span sample.Cover 124 125 := by
  apply Data.Span.one
  exact Data.toCover sample 124 804 (Data.Span.join (Data.Span.join pair_124_124 pair_124_316) (Data.Span.join pair_124_508 pair_124_700)) (by decide +kernel)
theorem line_125 : Data.Span sample.Cover 125 126 := by
  apply Data.Span.one
  exact Data.toCover sample 125 798 (Data.Span.join (Data.Span.join pair_125_125 pair_125_317) (Data.Span.join pair_125_509 pair_125_701)) (by decide +kernel)
theorem line_126 : Data.Span sample.Cover 126 127 := by
  apply Data.Span.one
  exact Data.toCover sample 126 797 (Data.Span.join (Data.Span.join pair_126_126 pair_126_318) (Data.Span.join pair_126_510 pair_126_702)) (by decide +kernel)
theorem line_127 : Data.Span sample.Cover 127 128 := by
  apply Data.Span.one
  exact Data.toCover sample 127 795 (Data.Span.join (Data.Span.join pair_127_127 pair_127_319) (Data.Span.join pair_127_511 pair_127_703)) (by decide +kernel)
theorem line_128 : Data.Span sample.Cover 128 129 := by
  apply Data.Span.one
  exact Data.toCover sample 128 795 (Data.Span.join (Data.Span.join pair_128_128 pair_128_320) (Data.Span.join pair_128_512 pair_128_704)) (by decide +kernel)
theorem line_129 : Data.Span sample.Cover 129 130 := by
  apply Data.Span.one
  exact Data.toCover sample 129 791 (Data.Span.join (Data.Span.join pair_129_129 pair_129_321) (Data.Span.join pair_129_513 pair_129_705)) (by decide +kernel)
theorem line_130 : Data.Span sample.Cover 130 131 := by
  apply Data.Span.one
  exact Data.toCover sample 130 780 (Data.Span.join (Data.Span.join pair_130_130 pair_130_322) (Data.Span.join pair_130_514 pair_130_706)) (by decide +kernel)
theorem line_131 : Data.Span sample.Cover 131 132 := by
  apply Data.Span.one
  exact Data.toCover sample 131 779 (Data.Span.join (Data.Span.join pair_131_131 pair_131_323) (Data.Span.join pair_131_515 pair_131_707)) (by decide +kernel)
theorem line_132 : Data.Span sample.Cover 132 133 := by
  apply Data.Span.one
  exact Data.toCover sample 132 778 (Data.Span.join (Data.Span.join pair_132_132 pair_132_324) (Data.Span.join pair_132_516 pair_132_708)) (by decide +kernel)
theorem line_133 : Data.Span sample.Cover 133 134 := by
  apply Data.Span.one
  exact Data.toCover sample 133 778 (Data.Span.join (Data.Span.join pair_133_133 pair_133_325) (Data.Span.join pair_133_517 pair_133_709)) (by decide +kernel)
theorem line_134 : Data.Span sample.Cover 134 135 := by
  apply Data.Span.one
  exact Data.toCover sample 134 777 (Data.Span.join (Data.Span.join pair_134_134 pair_134_326) (Data.Span.join pair_134_518 pair_134_710)) (by decide +kernel)
theorem line_135 : Data.Span sample.Cover 135 136 := by
  apply Data.Span.one
  exact Data.toCover sample 135 776 (Data.Span.join (Data.Span.join pair_135_135 pair_135_327) (Data.Span.join pair_135_519 pair_135_711)) (by decide +kernel)
theorem line_136 : Data.Span sample.Cover 136 137 := by
  apply Data.Span.one
  exact Data.toCover sample 136 772 (Data.Span.join (Data.Span.join pair_136_136 pair_136_328) (Data.Span.join pair_136_520 pair_136_712)) (by decide +kernel)
theorem line_137 : Data.Span sample.Cover 137 138 := by
  apply Data.Span.one
  exact Data.toCover sample 137 772 (Data.Span.join (Data.Span.join pair_137_137 pair_137_329) (Data.Span.join pair_137_521 pair_137_713)) (by decide +kernel)
theorem line_138 : Data.Span sample.Cover 138 139 := by
  apply Data.Span.one
  exact Data.toCover sample 138 772 (Data.Span.join (Data.Span.join pair_138_138 pair_138_330) (Data.Span.join pair_138_522 pair_138_714)) (by decide +kernel)
theorem line_139 : Data.Span sample.Cover 139 140 := by
  apply Data.Span.one
  exact Data.toCover sample 139 772 (Data.Span.join (Data.Span.join pair_139_139 pair_139_331) (Data.Span.join pair_139_523 pair_139_715)) (by decide +kernel)
theorem line_140 : Data.Span sample.Cover 140 141 := by
  apply Data.Span.one
  exact Data.toCover sample 140 772 (Data.Span.join (Data.Span.join pair_140_140 pair_140_332) (Data.Span.join pair_140_524 pair_140_716)) (by decide +kernel)
theorem line_141 : Data.Span sample.Cover 141 142 := by
  apply Data.Span.one
  exact Data.toCover sample 141 768 (Data.Span.join (Data.Span.join pair_141_141 pair_141_333) (Data.Span.join pair_141_525 pair_141_717)) (by decide +kernel)
theorem line_142 : Data.Span sample.Cover 142 143 := by
  apply Data.Span.one
  exact Data.toCover sample 142 766 (Data.Span.join (Data.Span.join pair_142_142 pair_142_334) (Data.Span.join pair_142_526 pair_142_718)) (by decide +kernel)
theorem line_143 : Data.Span sample.Cover 143 144 := by
  apply Data.Span.one
  exact Data.toCover sample 143 765 (Data.Span.join (Data.Span.join pair_143_143 pair_143_335) (Data.Span.join pair_143_527 pair_143_719)) (by decide +kernel)
theorem line_144 : Data.Span sample.Cover 144 145 := by
  apply Data.Span.one
  exact Data.toCover sample 144 763 (Data.Span.join (Data.Span.join pair_144_144 pair_144_336) (Data.Span.join pair_144_528 pair_144_720)) (by decide +kernel)
theorem line_145 : Data.Span sample.Cover 145 146 := by
  apply Data.Span.one
  exact Data.toCover sample 145 761 (Data.Span.join (Data.Span.join pair_145_145 pair_145_337) (Data.Span.join pair_145_529 pair_145_721)) (by decide +kernel)
theorem line_146 : Data.Span sample.Cover 146 147 := by
  apply Data.Span.one
  exact Data.toCover sample 146 758 (Data.Span.join (Data.Span.join pair_146_146 pair_146_338) (Data.Span.join pair_146_530 pair_146_722)) (by decide +kernel)
theorem line_147 : Data.Span sample.Cover 147 148 := by
  apply Data.Span.one
  exact Data.toCover sample 147 755 (Data.Span.join (Data.Span.join pair_147_147 pair_147_339) (Data.Span.join pair_147_531 pair_147_723)) (by decide +kernel)
theorem line_148 : Data.Span sample.Cover 148 149 := by
  apply Data.Span.one
  exact Data.toCover sample 148 753 (Data.Span.join (Data.Span.join pair_148_148 pair_148_340) (Data.Span.join pair_148_532 pair_148_724)) (by decide +kernel)
theorem line_149 : Data.Span sample.Cover 149 150 := by
  apply Data.Span.one
  exact Data.toCover sample 149 749 (Data.Span.join (Data.Span.join pair_149_149 pair_149_341) (Data.Span.join pair_149_533 pair_149_725)) (by decide +kernel)
theorem line_150 : Data.Span sample.Cover 150 151 := by
  apply Data.Span.one
  exact Data.toCover sample 150 748 (Data.Span.join (Data.Span.join pair_150_150 pair_150_342) (Data.Span.join pair_150_534 pair_150_726)) (by decide +kernel)
theorem line_151 : Data.Span sample.Cover 151 152 := by
  apply Data.Span.one
  exact Data.toCover sample 151 747 (Data.Span.join (Data.Span.join pair_151_151 pair_151_343) (Data.Span.join pair_151_535 pair_151_727)) (by decide +kernel)
theorem line_152 : Data.Span sample.Cover 152 153 := by
  apply Data.Span.one
  exact Data.toCover sample 152 745 (Data.Span.join (Data.Span.join pair_152_152 pair_152_344) (Data.Span.join pair_152_536 pair_152_728)) (by decide +kernel)
theorem line_153 : Data.Span sample.Cover 153 154 := by
  apply Data.Span.one
  exact Data.toCover sample 153 740 (Data.Span.join (Data.Span.join pair_153_153 pair_153_345) (Data.Span.join pair_153_537 pair_153_729)) (by decide +kernel)
theorem line_154 : Data.Span sample.Cover 154 155 := by
  apply Data.Span.one
  exact Data.toCover sample 154 740 (Data.Span.join (Data.Span.join pair_154_154 pair_154_346) (Data.Span.join pair_154_538 pair_154_730)) (by decide +kernel)
theorem line_155 : Data.Span sample.Cover 155 156 := by
  apply Data.Span.one
  exact Data.toCover sample 155 732 (Data.Span.join (Data.Span.join pair_155_155 pair_155_347) (Data.Span.join pair_155_539 pair_155_731)) (by decide +kernel)
theorem line_156 : Data.Span sample.Cover 156 157 := by
  apply Data.Span.one
  exact Data.toCover sample 156 728 (Data.Span.join pair_156_156 (Data.Span.join pair_156_348 pair_156_540)) (by decide +kernel)
theorem line_157 : Data.Span sample.Cover 157 158 := by
  apply Data.Span.one
  exact Data.toCover sample 157 726 (Data.Span.join pair_157_157 (Data.Span.join pair_157_349 pair_157_541)) (by decide +kernel)
theorem line_158 : Data.Span sample.Cover 158 159 := by
  apply Data.Span.one
  exact Data.toCover sample 158 726 (Data.Span.join pair_158_158 (Data.Span.join pair_158_350 pair_158_542)) (by decide +kernel)
theorem line_159 : Data.Span sample.Cover 159 160 := by
  apply Data.Span.one
  exact Data.toCover sample 159 725 (Data.Span.join pair_159_159 (Data.Span.join pair_159_351 pair_159_543)) (by decide +kernel)
theorem line_160 : Data.Span sample.Cover 160 161 := by
  apply Data.Span.one
  exact Data.toCover sample 160 725 (Data.Span.join pair_160_160 (Data.Span.join pair_160_352 pair_160_544)) (by decide +kernel)
theorem line_161 : Data.Span sample.Cover 161 162 := by
  apply Data.Span.one
  exact Data.toCover sample 161 725 (Data.Span.join pair_161_161 (Data.Span.join pair_161_353 pair_161_545)) (by decide +kernel)
theorem line_162 : Data.Span sample.Cover 162 163 := by
  apply Data.Span.one
  exact Data.toCover sample 162 723 (Data.Span.join pair_162_162 (Data.Span.join pair_162_354 pair_162_546)) (by decide +kernel)
theorem line_163 : Data.Span sample.Cover 163 164 := by
  apply Data.Span.one
  exact Data.toCover sample 163 723 (Data.Span.join pair_163_163 (Data.Span.join pair_163_355 pair_163_547)) (by decide +kernel)
theorem line_164 : Data.Span sample.Cover 164 165 := by
  apply Data.Span.one
  exact Data.toCover sample 164 719 (Data.Span.join pair_164_164 (Data.Span.join pair_164_356 pair_164_548)) (by decide +kernel)
theorem line_165 : Data.Span sample.Cover 165 166 := by
  apply Data.Span.one
  exact Data.toCover sample 165 716 (Data.Span.join pair_165_165 (Data.Span.join pair_165_357 pair_165_549)) (by decide +kernel)
theorem line_166 : Data.Span sample.Cover 166 167 := by
  apply Data.Span.one
  exact Data.toCover sample 166 716 (Data.Span.join pair_166_166 (Data.Span.join pair_166_358 pair_166_550)) (by decide +kernel)
theorem line_167 : Data.Span sample.Cover 167 168 := by
  apply Data.Span.one
  exact Data.toCover sample 167 706 (Data.Span.join pair_167_167 (Data.Span.join pair_167_359 pair_167_551)) (by decide +kernel)
theorem line_168 : Data.Span sample.Cover 168 169 := by
  apply Data.Span.one
  exact Data.toCover sample 168 706 (Data.Span.join pair_168_168 (Data.Span.join pair_168_360 pair_168_552)) (by decide +kernel)
theorem line_169 : Data.Span sample.Cover 169 170 := by
  apply Data.Span.one
  exact Data.toCover sample 169 704 (Data.Span.join pair_169_169 (Data.Span.join pair_169_361 pair_169_553)) (by decide +kernel)
theorem line_170 : Data.Span sample.Cover 170 171 := by
  apply Data.Span.one
  exact Data.toCover sample 170 703 (Data.Span.join pair_170_170 (Data.Span.join pair_170_362 pair_170_554)) (by decide +kernel)
theorem line_171 : Data.Span sample.Cover 171 172 := by
  apply Data.Span.one
  exact Data.toCover sample 171 703 (Data.Span.join pair_171_171 (Data.Span.join pair_171_363 pair_171_555)) (by decide +kernel)
theorem line_172 : Data.Span sample.Cover 172 173 := by
  apply Data.Span.one
  exact Data.toCover sample 172 691 (Data.Span.join pair_172_172 (Data.Span.join pair_172_364 pair_172_556)) (by decide +kernel)
theorem line_173 : Data.Span sample.Cover 173 174 := by
  apply Data.Span.one
  exact Data.toCover sample 173 689 (Data.Span.join pair_173_173 (Data.Span.join pair_173_365 pair_173_557)) (by decide +kernel)
theorem line_174 : Data.Span sample.Cover 174 175 := by
  apply Data.Span.one
  exact Data.toCover sample 174 688 (Data.Span.join pair_174_174 (Data.Span.join pair_174_366 pair_174_558)) (by decide +kernel)
theorem line_175 : Data.Span sample.Cover 175 176 := by
  apply Data.Span.one
  exact Data.toCover sample 175 687 (Data.Span.join pair_175_175 (Data.Span.join pair_175_367 pair_175_559)) (by decide +kernel)
theorem line_176 : Data.Span sample.Cover 176 177 := by
  apply Data.Span.one
  exact Data.toCover sample 176 685 (Data.Span.join pair_176_176 (Data.Span.join pair_176_368 pair_176_560)) (by decide +kernel)
theorem line_177 : Data.Span sample.Cover 177 178 := by
  apply Data.Span.one
  exact Data.toCover sample 177 684 (Data.Span.join pair_177_177 (Data.Span.join pair_177_369 pair_177_561)) (by decide +kernel)
theorem line_178 : Data.Span sample.Cover 178 179 := by
  apply Data.Span.one
  exact Data.toCover sample 178 681 (Data.Span.join pair_178_178 (Data.Span.join pair_178_370 pair_178_562)) (by decide +kernel)
theorem line_179 : Data.Span sample.Cover 179 180 := by
  apply Data.Span.one
  exact Data.toCover sample 179 680 (Data.Span.join pair_179_179 (Data.Span.join pair_179_371 pair_179_563)) (by decide +kernel)
theorem line_180 : Data.Span sample.Cover 180 181 := by
  apply Data.Span.one
  exact Data.toCover sample 180 680 (Data.Span.join pair_180_180 (Data.Span.join pair_180_372 pair_180_564)) (by decide +kernel)
theorem line_181 : Data.Span sample.Cover 181 182 := by
  apply Data.Span.one
  exact Data.toCover sample 181 680 (Data.Span.join pair_181_181 (Data.Span.join pair_181_373 pair_181_565)) (by decide +kernel)
theorem line_182 : Data.Span sample.Cover 182 183 := by
  apply Data.Span.one
  exact Data.toCover sample 182 667 (Data.Span.join pair_182_182 (Data.Span.join pair_182_374 pair_182_566)) (by decide +kernel)
theorem line_183 : Data.Span sample.Cover 183 184 := by
  apply Data.Span.one
  exact Data.toCover sample 183 667 (Data.Span.join pair_183_183 (Data.Span.join pair_183_375 pair_183_567)) (by decide +kernel)
theorem line_184 : Data.Span sample.Cover 184 185 := by
  apply Data.Span.one
  exact Data.toCover sample 184 662 (Data.Span.join pair_184_184 (Data.Span.join pair_184_376 pair_184_568)) (by decide +kernel)
theorem line_185 : Data.Span sample.Cover 185 186 := by
  apply Data.Span.one
  exact Data.toCover sample 185 658 (Data.Span.join pair_185_185 (Data.Span.join pair_185_377 pair_185_569)) (by decide +kernel)
theorem line_186 : Data.Span sample.Cover 186 187 := by
  apply Data.Span.one
  exact Data.toCover sample 186 658 (Data.Span.join pair_186_186 (Data.Span.join pair_186_378 pair_186_570)) (by decide +kernel)
theorem line_187 : Data.Span sample.Cover 187 188 := by
  apply Data.Span.one
  exact Data.toCover sample 187 658 (Data.Span.join pair_187_187 (Data.Span.join pair_187_379 pair_187_571)) (by decide +kernel)
theorem line_188 : Data.Span sample.Cover 188 189 := by
  apply Data.Span.one
  exact Data.toCover sample 188 658 (Data.Span.join pair_188_188 (Data.Span.join pair_188_380 pair_188_572)) (by decide +kernel)
theorem line_189 : Data.Span sample.Cover 189 190 := by
  apply Data.Span.one
  exact Data.toCover sample 189 658 (Data.Span.join pair_189_189 (Data.Span.join pair_189_381 pair_189_573)) (by decide +kernel)
theorem line_190 : Data.Span sample.Cover 190 191 := by
  apply Data.Span.one
  exact Data.toCover sample 190 657 (Data.Span.join pair_190_190 (Data.Span.join pair_190_382 pair_190_574)) (by decide +kernel)
theorem line_191 : Data.Span sample.Cover 191 192 := by
  apply Data.Span.one
  exact Data.toCover sample 191 656 (Data.Span.join pair_191_191 (Data.Span.join pair_191_383 pair_191_575)) (by decide +kernel)
theorem line_192 : Data.Span sample.Cover 192 193 := by
  apply Data.Span.one
  exact Data.toCover sample 192 656 (Data.Span.join pair_192_192 (Data.Span.join pair_192_384 pair_192_576)) (by decide +kernel)
theorem line_193 : Data.Span sample.Cover 193 194 := by
  apply Data.Span.one
  exact Data.toCover sample 193 654 (Data.Span.join pair_193_193 (Data.Span.join pair_193_385 pair_193_577)) (by decide +kernel)
theorem line_194 : Data.Span sample.Cover 194 195 := by
  apply Data.Span.one
  exact Data.toCover sample 194 653 (Data.Span.join pair_194_194 (Data.Span.join pair_194_386 pair_194_578)) (by decide +kernel)
theorem line_195 : Data.Span sample.Cover 195 196 := by
  apply Data.Span.one
  exact Data.toCover sample 195 652 (Data.Span.join pair_195_195 (Data.Span.join pair_195_387 pair_195_579)) (by decide +kernel)
theorem line_196 : Data.Span sample.Cover 196 197 := by
  apply Data.Span.one
  exact Data.toCover sample 196 645 (Data.Span.join pair_196_196 (Data.Span.join pair_196_388 pair_196_580)) (by decide +kernel)
theorem line_197 : Data.Span sample.Cover 197 198 := by
  apply Data.Span.one
  exact Data.toCover sample 197 642 (Data.Span.join pair_197_197 (Data.Span.join pair_197_389 pair_197_581)) (by decide +kernel)
theorem line_198 : Data.Span sample.Cover 198 199 := by
  apply Data.Span.one
  exact Data.toCover sample 198 641 (Data.Span.join pair_198_198 (Data.Span.join pair_198_390 pair_198_582)) (by decide +kernel)
theorem line_199 : Data.Span sample.Cover 199 200 := by
  apply Data.Span.one
  exact Data.toCover sample 199 639 (Data.Span.join pair_199_199 (Data.Span.join pair_199_391 pair_199_583)) (by decide +kernel)
theorem line_200 : Data.Span sample.Cover 200 201 := by
  apply Data.Span.one
  exact Data.toCover sample 200 638 (Data.Span.join pair_200_200 (Data.Span.join pair_200_392 pair_200_584)) (by decide +kernel)
theorem line_201 : Data.Span sample.Cover 201 202 := by
  apply Data.Span.one
  exact Data.toCover sample 201 637 (Data.Span.join pair_201_201 (Data.Span.join pair_201_393 pair_201_585)) (by decide +kernel)
theorem line_202 : Data.Span sample.Cover 202 203 := by
  apply Data.Span.one
  exact Data.toCover sample 202 636 (Data.Span.join pair_202_202 (Data.Span.join pair_202_394 pair_202_586)) (by decide +kernel)
theorem line_203 : Data.Span sample.Cover 203 204 := by
  apply Data.Span.one
  exact Data.toCover sample 203 636 (Data.Span.join pair_203_203 (Data.Span.join pair_203_395 pair_203_587)) (by decide +kernel)
theorem line_204 : Data.Span sample.Cover 204 205 := by
  apply Data.Span.one
  exact Data.toCover sample 204 635 (Data.Span.join pair_204_204 (Data.Span.join pair_204_396 pair_204_588)) (by decide +kernel)
theorem line_205 : Data.Span sample.Cover 205 206 := by
  apply Data.Span.one
  exact Data.toCover sample 205 635 (Data.Span.join pair_205_205 (Data.Span.join pair_205_397 pair_205_589)) (by decide +kernel)
theorem line_206 : Data.Span sample.Cover 206 207 := by
  apply Data.Span.one
  exact Data.toCover sample 206 633 (Data.Span.join pair_206_206 (Data.Span.join pair_206_398 pair_206_590)) (by decide +kernel)
theorem line_207 : Data.Span sample.Cover 207 208 := by
  apply Data.Span.one
  exact Data.toCover sample 207 629 (Data.Span.join pair_207_207 (Data.Span.join pair_207_399 pair_207_591)) (by decide +kernel)
theorem line_208 : Data.Span sample.Cover 208 209 := by
  apply Data.Span.one
  exact Data.toCover sample 208 625 (Data.Span.join pair_208_208 (Data.Span.join pair_208_400 pair_208_592)) (by decide +kernel)
theorem line_209 : Data.Span sample.Cover 209 210 := by
  apply Data.Span.one
  exact Data.toCover sample 209 624 (Data.Span.join pair_209_209 (Data.Span.join pair_209_401 pair_209_593)) (by decide +kernel)
theorem line_210 : Data.Span sample.Cover 210 211 := by
  apply Data.Span.one
  exact Data.toCover sample 210 623 (Data.Span.join pair_210_210 (Data.Span.join pair_210_402 pair_210_594)) (by decide +kernel)
theorem line_211 : Data.Span sample.Cover 211 212 := by
  apply Data.Span.one
  exact Data.toCover sample 211 618 (Data.Span.join pair_211_211 (Data.Span.join pair_211_403 pair_211_595)) (by decide +kernel)
theorem line_212 : Data.Span sample.Cover 212 213 := by
  apply Data.Span.one
  exact Data.toCover sample 212 618 (Data.Span.join pair_212_212 (Data.Span.join pair_212_404 pair_212_596)) (by decide +kernel)
theorem line_213 : Data.Span sample.Cover 213 214 := by
  apply Data.Span.one
  exact Data.toCover sample 213 618 (Data.Span.join pair_213_213 (Data.Span.join pair_213_405 pair_213_597)) (by decide +kernel)
theorem line_214 : Data.Span sample.Cover 214 215 := by
  apply Data.Span.one
  exact Data.toCover sample 214 615 (Data.Span.join pair_214_214 (Data.Span.join pair_214_406 pair_214_598)) (by decide +kernel)
theorem line_215 : Data.Span sample.Cover 215 216 := by
  apply Data.Span.one
  exact Data.toCover sample 215 615 (Data.Span.join pair_215_215 (Data.Span.join pair_215_407 pair_215_599)) (by decide +kernel)
theorem line_216 : Data.Span sample.Cover 216 217 := by
  apply Data.Span.one
  exact Data.toCover sample 216 613 (Data.Span.join pair_216_216 (Data.Span.join pair_216_408 pair_216_600)) (by decide +kernel)
theorem line_217 : Data.Span sample.Cover 217 218 := by
  apply Data.Span.one
  exact Data.toCover sample 217 613 (Data.Span.join pair_217_217 (Data.Span.join pair_217_409 pair_217_601)) (by decide +kernel)
theorem line_218 : Data.Span sample.Cover 218 219 := by
  apply Data.Span.one
  exact Data.toCover sample 218 613 (Data.Span.join pair_218_218 (Data.Span.join pair_218_410 pair_218_602)) (by decide +kernel)
theorem line_219 : Data.Span sample.Cover 219 220 := by
  apply Data.Span.one
  exact Data.toCover sample 219 612 (Data.Span.join pair_219_219 (Data.Span.join pair_219_411 pair_219_603)) (by decide +kernel)
theorem line_220 : Data.Span sample.Cover 220 221 := by
  apply Data.Span.one
  exact Data.toCover sample 220 608 (Data.Span.join pair_220_220 (Data.Span.join pair_220_412 pair_220_604)) (by decide +kernel)
theorem line_221 : Data.Span sample.Cover 221 222 := by
  apply Data.Span.one
  exact Data.toCover sample 221 607 (Data.Span.join pair_221_221 (Data.Span.join pair_221_413 pair_221_605)) (by decide +kernel)
theorem line_222 : Data.Span sample.Cover 222 223 := by
  apply Data.Span.one
  exact Data.toCover sample 222 604 (Data.Span.join pair_222_222 pair_222_414) (by decide +kernel)
theorem line_223 : Data.Span sample.Cover 223 224 := by
  apply Data.Span.one
  exact Data.toCover sample 223 598 (Data.Span.join pair_223_223 pair_223_415) (by decide +kernel)
theorem line_224 : Data.Span sample.Cover 224 225 := by
  apply Data.Span.one
  exact Data.toCover sample 224 596 (Data.Span.join pair_224_224 pair_224_416) (by decide +kernel)
theorem line_225 : Data.Span sample.Cover 225 226 := by
  apply Data.Span.one
  exact Data.toCover sample 225 596 (Data.Span.join pair_225_225 pair_225_417) (by decide +kernel)
theorem line_226 : Data.Span sample.Cover 226 227 := by
  apply Data.Span.one
  exact Data.toCover sample 226 595 (Data.Span.join pair_226_226 pair_226_418) (by decide +kernel)
theorem line_227 : Data.Span sample.Cover 227 228 := by
  apply Data.Span.one
  exact Data.toCover sample 227 591 (Data.Span.join pair_227_227 pair_227_419) (by decide +kernel)
theorem line_228 : Data.Span sample.Cover 228 229 := by
  apply Data.Span.one
  exact Data.toCover sample 228 591 (Data.Span.join pair_228_228 pair_228_420) (by decide +kernel)
theorem line_229 : Data.Span sample.Cover 229 230 := by
  apply Data.Span.one
  exact Data.toCover sample 229 591 (Data.Span.join pair_229_229 pair_229_421) (by decide +kernel)
theorem line_230 : Data.Span sample.Cover 230 231 := by
  apply Data.Span.one
  exact Data.toCover sample 230 589 (Data.Span.join pair_230_230 pair_230_422) (by decide +kernel)
theorem line_231 : Data.Span sample.Cover 231 232 := by
  apply Data.Span.one
  exact Data.toCover sample 231 589 (Data.Span.join pair_231_231 pair_231_423) (by decide +kernel)
theorem line_232 : Data.Span sample.Cover 232 233 := by
  apply Data.Span.one
  exact Data.toCover sample 232 586 (Data.Span.join pair_232_232 pair_232_424) (by decide +kernel)
theorem line_233 : Data.Span sample.Cover 233 234 := by
  apply Data.Span.one
  exact Data.toCover sample 233 585 (Data.Span.join pair_233_233 pair_233_425) (by decide +kernel)
theorem line_234 : Data.Span sample.Cover 234 235 := by
  apply Data.Span.one
  exact Data.toCover sample 234 583 (Data.Span.join pair_234_234 pair_234_426) (by decide +kernel)
theorem line_235 : Data.Span sample.Cover 235 236 := by
  apply Data.Span.one
  exact Data.toCover sample 235 582 (Data.Span.join pair_235_235 pair_235_427) (by decide +kernel)
theorem line_236 : Data.Span sample.Cover 236 237 := by
  apply Data.Span.one
  exact Data.toCover sample 236 581 (Data.Span.join pair_236_236 pair_236_428) (by decide +kernel)
theorem line_237 : Data.Span sample.Cover 237 238 := by
  apply Data.Span.one
  exact Data.toCover sample 237 575 (Data.Span.join pair_237_237 pair_237_429) (by decide +kernel)
theorem line_238 : Data.Span sample.Cover 238 239 := by
  apply Data.Span.one
  exact Data.toCover sample 238 575 (Data.Span.join pair_238_238 pair_238_430) (by decide +kernel)
theorem line_239 : Data.Span sample.Cover 239 240 := by
  apply Data.Span.one
  exact Data.toCover sample 239 574 (Data.Span.join pair_239_239 pair_239_431) (by decide +kernel)
theorem line_240 : Data.Span sample.Cover 240 241 := by
  apply Data.Span.one
  exact Data.toCover sample 240 572 (Data.Span.join pair_240_240 pair_240_432) (by decide +kernel)
theorem line_241 : Data.Span sample.Cover 241 242 := by
  apply Data.Span.one
  exact Data.toCover sample 241 568 (Data.Span.join pair_241_241 pair_241_433) (by decide +kernel)
theorem line_242 : Data.Span sample.Cover 242 243 := by
  apply Data.Span.one
  exact Data.toCover sample 242 568 (Data.Span.join pair_242_242 pair_242_434) (by decide +kernel)
theorem line_243 : Data.Span sample.Cover 243 244 := by
  apply Data.Span.one
  exact Data.toCover sample 243 568 (Data.Span.join pair_243_243 pair_243_435) (by decide +kernel)
theorem line_244 : Data.Span sample.Cover 244 245 := by
  apply Data.Span.one
  exact Data.toCover sample 244 568 (Data.Span.join pair_244_244 pair_244_436) (by decide +kernel)
theorem line_245 : Data.Span sample.Cover 245 246 := by
  apply Data.Span.one
  exact Data.toCover sample 245 568 (Data.Span.join pair_245_245 pair_245_437) (by decide +kernel)
theorem line_246 : Data.Span sample.Cover 246 247 := by
  apply Data.Span.one
  exact Data.toCover sample 246 566 (Data.Span.join pair_246_246 pair_246_438) (by decide +kernel)
theorem line_247 : Data.Span sample.Cover 247 248 := by
  apply Data.Span.one
  exact Data.toCover sample 247 565 (Data.Span.join pair_247_247 pair_247_439) (by decide +kernel)
theorem line_248 : Data.Span sample.Cover 248 249 := by
  apply Data.Span.one
  exact Data.toCover sample 248 565 (Data.Span.join pair_248_248 pair_248_440) (by decide +kernel)
theorem line_249 : Data.Span sample.Cover 249 250 := by
  apply Data.Span.one
  exact Data.toCover sample 249 565 (Data.Span.join pair_249_249 pair_249_441) (by decide +kernel)
theorem line_250 : Data.Span sample.Cover 250 251 := by
  apply Data.Span.one
  exact Data.toCover sample 250 565 (Data.Span.join pair_250_250 pair_250_442) (by decide +kernel)
theorem line_251 : Data.Span sample.Cover 251 252 := by
  apply Data.Span.one
  exact Data.toCover sample 251 564 (Data.Span.join pair_251_251 pair_251_443) (by decide +kernel)
theorem line_252 : Data.Span sample.Cover 252 253 := by
  apply Data.Span.one
  exact Data.toCover sample 252 562 (Data.Span.join pair_252_252 pair_252_444) (by decide +kernel)
theorem line_253 : Data.Span sample.Cover 253 254 := by
  apply Data.Span.one
  exact Data.toCover sample 253 560 (Data.Span.join pair_253_253 pair_253_445) (by decide +kernel)
theorem line_254 : Data.Span sample.Cover 254 255 := by
  apply Data.Span.one
  exact Data.toCover sample 254 558 (Data.Span.join pair_254_254 pair_254_446) (by decide +kernel)
theorem line_255 : Data.Span sample.Cover 255 256 := by
  apply Data.Span.one
  exact Data.toCover sample 255 558 (Data.Span.join pair_255_255 pair_255_447) (by decide +kernel)
theorem line_256 : Data.Span sample.Cover 256 257 := by
  apply Data.Span.one
  exact Data.toCover sample 256 558 (Data.Span.join pair_256_256 pair_256_448) (by decide +kernel)
theorem line_257 : Data.Span sample.Cover 257 258 := by
  apply Data.Span.one
  exact Data.toCover sample 257 558 (Data.Span.join pair_257_257 pair_257_449) (by decide +kernel)
theorem line_258 : Data.Span sample.Cover 258 259 := by
  apply Data.Span.one
  exact Data.toCover sample 258 557 (Data.Span.join pair_258_258 pair_258_450) (by decide +kernel)
theorem line_259 : Data.Span sample.Cover 259 260 := by
  apply Data.Span.one
  exact Data.toCover sample 259 555 (Data.Span.join pair_259_259 pair_259_451) (by decide +kernel)
theorem line_260 : Data.Span sample.Cover 260 261 := by
  apply Data.Span.one
  exact Data.toCover sample 260 553 (Data.Span.join pair_260_260 pair_260_452) (by decide +kernel)
theorem line_261 : Data.Span sample.Cover 261 262 := by
  apply Data.Span.one
  exact Data.toCover sample 261 553 (Data.Span.join pair_261_261 pair_261_453) (by decide +kernel)
theorem line_262 : Data.Span sample.Cover 262 263 := by
  apply Data.Span.one
  exact Data.toCover sample 262 550 (Data.Span.join pair_262_262 pair_262_454) (by decide +kernel)
theorem line_263 : Data.Span sample.Cover 263 264 := by
  apply Data.Span.one
  exact Data.toCover sample 263 549 (Data.Span.join pair_263_263 pair_263_455) (by decide +kernel)
theorem line_264 : Data.Span sample.Cover 264 265 := by
  apply Data.Span.one
  exact Data.toCover sample 264 548 (Data.Span.join pair_264_264 pair_264_456) (by decide +kernel)
theorem line_265 : Data.Span sample.Cover 265 266 := by
  apply Data.Span.one
  exact Data.toCover sample 265 547 (Data.Span.join pair_265_265 pair_265_457) (by decide +kernel)
theorem line_266 : Data.Span sample.Cover 266 267 := by
  apply Data.Span.one
  exact Data.toCover sample 266 545 (Data.Span.join pair_266_266 pair_266_458) (by decide +kernel)
theorem line_267 : Data.Span sample.Cover 267 268 := by
  apply Data.Span.one
  exact Data.toCover sample 267 545 (Data.Span.join pair_267_267 pair_267_459) (by decide +kernel)
theorem line_268 : Data.Span sample.Cover 268 269 := by
  apply Data.Span.one
  exact Data.toCover sample 268 544 (Data.Span.join pair_268_268 pair_268_460) (by decide +kernel)
theorem line_269 : Data.Span sample.Cover 269 270 := by
  apply Data.Span.one
  exact Data.toCover sample 269 544 (Data.Span.join pair_269_269 pair_269_461) (by decide +kernel)
theorem line_270 : Data.Span sample.Cover 270 271 := by
  apply Data.Span.one
  exact Data.toCover sample 270 543 (Data.Span.join pair_270_270 pair_270_462) (by decide +kernel)
theorem line_271 : Data.Span sample.Cover 271 272 := by
  apply Data.Span.one
  exact Data.toCover sample 271 542 (Data.Span.join pair_271_271 pair_271_463) (by decide +kernel)
theorem line_272 : Data.Span sample.Cover 272 273 := by
  apply Data.Span.one
  exact Data.toCover sample 272 540 (Data.Span.join pair_272_272 pair_272_464) (by decide +kernel)
theorem line_273 : Data.Span sample.Cover 273 274 := by
  apply Data.Span.one
  exact Data.toCover sample 273 540 (Data.Span.join pair_273_273 pair_273_465) (by decide +kernel)
theorem line_274 : Data.Span sample.Cover 274 275 := by
  apply Data.Span.one
  exact Data.toCover sample 274 540 (Data.Span.join pair_274_274 pair_274_466) (by decide +kernel)
theorem line_275 : Data.Span sample.Cover 275 276 := by
  apply Data.Span.one
  exact Data.toCover sample 275 540 (Data.Span.join pair_275_275 pair_275_467) (by decide +kernel)
theorem line_276 : Data.Span sample.Cover 276 277 := by
  apply Data.Span.one
  exact Data.toCover sample 276 536 (Data.Span.join pair_276_276 pair_276_468) (by decide +kernel)
theorem line_277 : Data.Span sample.Cover 277 278 := by
  apply Data.Span.one
  exact Data.toCover sample 277 533 (Data.Span.join pair_277_277 pair_277_469) (by decide +kernel)
theorem line_278 : Data.Span sample.Cover 278 279 := by
  apply Data.Span.one
  exact Data.toCover sample 278 533 (Data.Span.join pair_278_278 pair_278_470) (by decide +kernel)
theorem line_279 : Data.Span sample.Cover 279 280 := by
  apply Data.Span.one
  exact Data.toCover sample 279 532 (Data.Span.join pair_279_279 pair_279_471) (by decide +kernel)
theorem line_280 : Data.Span sample.Cover 280 281 := by
  apply Data.Span.one
  exact Data.toCover sample 280 531 (Data.Span.join pair_280_280 pair_280_472) (by decide +kernel)
theorem line_281 : Data.Span sample.Cover 281 282 := by
  apply Data.Span.one
  exact Data.toCover sample 281 531 (Data.Span.join pair_281_281 pair_281_473) (by decide +kernel)
theorem line_282 : Data.Span sample.Cover 282 283 := by
  apply Data.Span.one
  exact Data.toCover sample 282 531 (Data.Span.join pair_282_282 pair_282_474) (by decide +kernel)
theorem line_283 : Data.Span sample.Cover 283 284 := by
  apply Data.Span.one
  exact Data.toCover sample 283 531 (Data.Span.join pair_283_283 pair_283_475) (by decide +kernel)
theorem line_284 : Data.Span sample.Cover 284 285 := by
  apply Data.Span.one
  exact Data.toCover sample 284 529 (Data.Span.join pair_284_284 pair_284_476) (by decide +kernel)
theorem line_285 : Data.Span sample.Cover 285 286 := by
  apply Data.Span.one
  exact Data.toCover sample 285 529 (Data.Span.join pair_285_285 pair_285_477) (by decide +kernel)
theorem line_286 : Data.Span sample.Cover 286 287 := by
  apply Data.Span.one
  exact Data.toCover sample 286 526 (Data.Span.join pair_286_286 pair_286_478) (by decide +kernel)
theorem line_287 : Data.Span sample.Cover 287 288 := by
  apply Data.Span.one
  exact Data.toCover sample 287 526 (Data.Span.join pair_287_287 pair_287_479) (by decide +kernel)
theorem line_288 : Data.Span sample.Cover 288 289 := by
  apply Data.Span.one
  exact Data.toCover sample 288 524 (Data.Span.join pair_288_288 pair_288_480) (by decide +kernel)
theorem line_289 : Data.Span sample.Cover 289 290 := by
  apply Data.Span.one
  exact Data.toCover sample 289 524 (Data.Span.join pair_289_289 pair_289_481) (by decide +kernel)
theorem line_290 : Data.Span sample.Cover 290 291 := by
  apply Data.Span.one
  exact Data.toCover sample 290 519 (Data.Span.join pair_290_290 pair_290_482) (by decide +kernel)
theorem line_291 : Data.Span sample.Cover 291 292 := by
  apply Data.Span.one
  exact Data.toCover sample 291 518 (Data.Span.join pair_291_291 pair_291_483) (by decide +kernel)
theorem line_292 : Data.Span sample.Cover 292 293 := by
  apply Data.Span.one
  exact Data.toCover sample 292 518 (Data.Span.join pair_292_292 pair_292_484) (by decide +kernel)
theorem line_293 : Data.Span sample.Cover 293 294 := by
  apply Data.Span.one
  exact Data.toCover sample 293 518 (Data.Span.join pair_293_293 pair_293_485) (by decide +kernel)
theorem line_294 : Data.Span sample.Cover 294 295 := by
  apply Data.Span.one
  exact Data.toCover sample 294 518 (Data.Span.join pair_294_294 pair_294_486) (by decide +kernel)
theorem line_295 : Data.Span sample.Cover 295 296 := by
  apply Data.Span.one
  exact Data.toCover sample 295 518 (Data.Span.join pair_295_295 pair_295_487) (by decide +kernel)
theorem line_296 : Data.Span sample.Cover 296 297 := by
  apply Data.Span.one
  exact Data.toCover sample 296 518 (Data.Span.join pair_296_296 pair_296_488) (by decide +kernel)
theorem line_297 : Data.Span sample.Cover 297 298 := by
  apply Data.Span.one
  exact Data.toCover sample 297 518 (Data.Span.join pair_297_297 pair_297_489) (by decide +kernel)
theorem line_298 : Data.Span sample.Cover 298 299 := by
  apply Data.Span.one
  exact Data.toCover sample 298 512 (Data.Span.join pair_298_298 pair_298_490) (by decide +kernel)
theorem line_299 : Data.Span sample.Cover 299 300 := by
  apply Data.Span.one
  exact Data.toCover sample 299 511 (Data.Span.join pair_299_299 pair_299_491) (by decide +kernel)
theorem line_300 : Data.Span sample.Cover 300 301 := by
  apply Data.Span.one
  exact Data.toCover sample 300 511 (Data.Span.join pair_300_300 pair_300_492) (by decide +kernel)
theorem line_301 : Data.Span sample.Cover 301 302 := by
  apply Data.Span.one
  exact Data.toCover sample 301 511 (Data.Span.join pair_301_301 pair_301_493) (by decide +kernel)
theorem line_302 : Data.Span sample.Cover 302 303 := by
  apply Data.Span.one
  exact Data.toCover sample 302 511 (Data.Span.join pair_302_302 pair_302_494) (by decide +kernel)
theorem line_303 : Data.Span sample.Cover 303 304 := by
  apply Data.Span.one
  exact Data.toCover sample 303 509 (Data.Span.join pair_303_303 pair_303_495) (by decide +kernel)
theorem line_304 : Data.Span sample.Cover 304 305 := by
  apply Data.Span.one
  exact Data.toCover sample 304 509 (Data.Span.join pair_304_304 pair_304_496) (by decide +kernel)
theorem line_305 : Data.Span sample.Cover 305 306 := by
  apply Data.Span.one
  exact Data.toCover sample 305 509 (Data.Span.join pair_305_305 pair_305_497) (by decide +kernel)
theorem line_306 : Data.Span sample.Cover 306 307 := by
  apply Data.Span.one
  exact Data.toCover sample 306 509 (Data.Span.join pair_306_306 pair_306_498) (by decide +kernel)
theorem line_307 : Data.Span sample.Cover 307 308 := by
  apply Data.Span.one
  exact Data.toCover sample 307 509 (Data.Span.join pair_307_307 pair_307_499) (by decide +kernel)
theorem line_308 : Data.Span sample.Cover 308 309 := by
  apply Data.Span.one
  exact Data.toCover sample 308 509 (Data.Span.join pair_308_308 pair_308_500) (by decide +kernel)
theorem line_309 : Data.Span sample.Cover 309 310 := by
  apply Data.Span.one
  exact Data.toCover sample 309 508 (Data.Span.join pair_309_309 pair_309_501) (by decide +kernel)
theorem line_310 : Data.Span sample.Cover 310 311 := by
  apply Data.Span.one
  exact Data.toCover sample 310 507 (Data.Span.join pair_310_310 pair_310_502) (by decide +kernel)
theorem line_311 : Data.Span sample.Cover 311 312 := by
  apply Data.Span.one
  exact Data.toCover sample 311 506 (Data.Span.join pair_311_311 pair_311_503) (by decide +kernel)
theorem line_312 : Data.Span sample.Cover 312 313 := by
  apply Data.Span.one
  exact Data.toCover sample 312 506 (Data.Span.join pair_312_312 pair_312_504) (by decide +kernel)
theorem line_313 : Data.Span sample.Cover 313 314 := by
  apply Data.Span.one
  exact Data.toCover sample 313 504 pair_313_313 (by decide +kernel)
theorem line_314 : Data.Span sample.Cover 314 315 := by
  apply Data.Span.one
  exact Data.toCover sample 314 504 pair_314_314 (by decide +kernel)
theorem line_315 : Data.Span sample.Cover 315 316 := by
  apply Data.Span.one
  exact Data.toCover sample 315 503 pair_315_315 (by decide +kernel)
theorem line_316 : Data.Span sample.Cover 316 317 := by
  apply Data.Span.one
  exact Data.toCover sample 316 502 pair_316_316 (by decide +kernel)
theorem line_317 : Data.Span sample.Cover 317 318 := by
  apply Data.Span.one
  exact Data.toCover sample 317 502 pair_317_317 (by decide +kernel)
theorem line_318 : Data.Span sample.Cover 318 319 := by
  apply Data.Span.one
  exact Data.toCover sample 318 497 pair_318_318 (by decide +kernel)
theorem line_319 : Data.Span sample.Cover 319 320 := by
  apply Data.Span.one
  exact Data.toCover sample 319 497 pair_319_319 (by decide +kernel)
theorem line_320 : Data.Span sample.Cover 320 321 := by
  apply Data.Span.one
  exact Data.toCover sample 320 497 pair_320_320 (by decide +kernel)
theorem line_321 : Data.Span sample.Cover 321 322 := by
  apply Data.Span.one
  exact Data.toCover sample 321 497 pair_321_321 (by decide +kernel)
theorem line_322 : Data.Span sample.Cover 322 323 := by
  apply Data.Span.one
  exact Data.toCover sample 322 497 pair_322_322 (by decide +kernel)
theorem line_323 : Data.Span sample.Cover 323 324 := by
  apply Data.Span.one
  exact Data.toCover sample 323 497 pair_323_323 (by decide +kernel)
theorem line_324 : Data.Span sample.Cover 324 325 := by
  apply Data.Span.one
  exact Data.toCover sample 324 497 pair_324_324 (by decide +kernel)
theorem line_325 : Data.Span sample.Cover 325 326 := by
  apply Data.Span.one
  exact Data.toCover sample 325 492 pair_325_325 (by decide +kernel)
theorem line_326 : Data.Span sample.Cover 326 327 := by
  apply Data.Span.one
  exact Data.toCover sample 326 486 pair_326_326 (by decide +kernel)
theorem line_327 : Data.Span sample.Cover 327 328 := by
  apply Data.Span.one
  exact Data.toCover sample 327 486 pair_327_327 (by decide +kernel)
theorem line_328 : Data.Span sample.Cover 328 329 := by
  apply Data.Span.one
  exact Data.toCover sample 328 485 pair_328_328 (by decide +kernel)
theorem line_329 : Data.Span sample.Cover 329 330 := by
  apply Data.Span.one
  exact Data.toCover sample 329 484 pair_329_329 (by decide +kernel)
theorem line_330 : Data.Span sample.Cover 330 331 := by
  apply Data.Span.one
  exact Data.toCover sample 330 483 pair_330_330 (by decide +kernel)
theorem line_331 : Data.Span sample.Cover 331 332 := by
  apply Data.Span.one
  exact Data.toCover sample 331 480 pair_331_331 (by decide +kernel)
theorem line_332 : Data.Span sample.Cover 332 333 := by
  apply Data.Span.one
  exact Data.toCover sample 332 479 pair_332_332 (by decide +kernel)
theorem line_333 : Data.Span sample.Cover 333 334 := by
  apply Data.Span.one
  exact Data.toCover sample 333 479 pair_333_333 (by decide +kernel)
theorem line_334 : Data.Span sample.Cover 334 335 := by
  apply Data.Span.one
  exact Data.toCover sample 334 478 pair_334_334 (by decide +kernel)
theorem line_335 : Data.Span sample.Cover 335 336 := by
  apply Data.Span.one
  exact Data.toCover sample 335 477 pair_335_335 (by decide +kernel)
theorem line_336 : Data.Span sample.Cover 336 337 := by
  apply Data.Span.one
  exact Data.toCover sample 336 476 pair_336_336 (by decide +kernel)
theorem line_337 : Data.Span sample.Cover 337 338 := by
  apply Data.Span.one
  exact Data.toCover sample 337 475 pair_337_337 (by decide +kernel)
theorem line_338 : Data.Span sample.Cover 338 339 := by
  apply Data.Span.one
  exact Data.toCover sample 338 475 pair_338_338 (by decide +kernel)
theorem line_339 : Data.Span sample.Cover 339 340 := by
  apply Data.Span.one
  exact Data.toCover sample 339 474 pair_339_339 (by decide +kernel)
theorem line_340 : Data.Span sample.Cover 340 341 := by
  apply Data.Span.one
  exact Data.toCover sample 340 474 pair_340_340 (by decide +kernel)
theorem line_341 : Data.Span sample.Cover 341 342 := by
  apply Data.Span.one
  exact Data.toCover sample 341 474 pair_341_341 (by decide +kernel)
theorem line_342 : Data.Span sample.Cover 342 343 := by
  apply Data.Span.one
  exact Data.toCover sample 342 474 pair_342_342 (by decide +kernel)
theorem line_343 : Data.Span sample.Cover 343 344 := by
  apply Data.Span.one
  exact Data.toCover sample 343 474 pair_343_343 (by decide +kernel)
theorem line_344 : Data.Span sample.Cover 344 345 := by
  apply Data.Span.one
  exact Data.toCover sample 344 474 pair_344_344 (by decide +kernel)
theorem line_345 : Data.Span sample.Cover 345 346 := by
  apply Data.Span.one
  exact Data.toCover sample 345 471 pair_345_345 (by decide +kernel)
theorem line_346 : Data.Span sample.Cover 346 347 := by
  apply Data.Span.one
  exact Data.toCover sample 346 470 pair_346_346 (by decide +kernel)
theorem line_347 : Data.Span sample.Cover 347 348 := by
  apply Data.Span.one
  exact Data.toCover sample 347 467 pair_347_347 (by decide +kernel)
theorem line_348 : Data.Span sample.Cover 348 349 := by
  apply Data.Span.one
  exact Data.toCover sample 348 464 pair_348_348 (by decide +kernel)
theorem line_349 : Data.Span sample.Cover 349 350 := by
  apply Data.Span.one
  exact Data.toCover sample 349 463 pair_349_349 (by decide +kernel)
theorem line_350 : Data.Span sample.Cover 350 351 := by
  apply Data.Span.one
  exact Data.toCover sample 350 463 pair_350_350 (by decide +kernel)
theorem line_351 : Data.Span sample.Cover 351 352 := by
  apply Data.Span.one
  exact Data.toCover sample 351 463 pair_351_351 (by decide +kernel)
theorem line_352 : Data.Span sample.Cover 352 353 := by
  apply Data.Span.one
  exact Data.toCover sample 352 463 pair_352_352 (by decide +kernel)
theorem line_353 : Data.Span sample.Cover 353 354 := by
  apply Data.Span.one
  exact Data.toCover sample 353 462 pair_353_353 (by decide +kernel)
theorem line_354 : Data.Span sample.Cover 354 355 := by
  apply Data.Span.one
  exact Data.toCover sample 354 462 pair_354_354 (by decide +kernel)
theorem line_355 : Data.Span sample.Cover 355 356 := by
  apply Data.Span.one
  exact Data.toCover sample 355 460 pair_355_355 (by decide +kernel)
theorem line_356 : Data.Span sample.Cover 356 357 := by
  apply Data.Span.one
  exact Data.toCover sample 356 460 pair_356_356 (by decide +kernel)
theorem line_357 : Data.Span sample.Cover 357 358 := by
  apply Data.Span.one
  exact Data.toCover sample 357 460 pair_357_357 (by decide +kernel)
theorem line_358 : Data.Span sample.Cover 358 359 := by
  apply Data.Span.one
  exact Data.toCover sample 358 460 pair_358_358 (by decide +kernel)
theorem line_359 : Data.Span sample.Cover 359 360 := by
  apply Data.Span.one
  exact Data.toCover sample 359 460 pair_359_359 (by decide +kernel)
theorem line_360 : Data.Span sample.Cover 360 361 := by
  apply Data.Span.one
  exact Data.toCover sample 360 460 pair_360_360 (by decide +kernel)
theorem line_361 : Data.Span sample.Cover 361 362 := by
  apply Data.Span.one
  exact Data.toCover sample 361 460 pair_361_361 (by decide +kernel)
theorem line_362 : Data.Span sample.Cover 362 363 := by
  apply Data.Span.one
  exact Data.toCover sample 362 459 pair_362_362 (by decide +kernel)
theorem line_363 : Data.Span sample.Cover 363 364 := by
  apply Data.Span.one
  exact Data.toCover sample 363 459 pair_363_363 (by decide +kernel)
theorem line_364 : Data.Span sample.Cover 364 365 := by
  apply Data.Span.one
  exact Data.toCover sample 364 459 pair_364_364 (by decide +kernel)
theorem line_365 : Data.Span sample.Cover 365 366 := by
  apply Data.Span.one
  exact Data.toCover sample 365 459 pair_365_365 (by decide +kernel)
theorem line_366 : Data.Span sample.Cover 366 367 := by
  apply Data.Span.one
  exact Data.toCover sample 366 459 pair_366_366 (by decide +kernel)
theorem line_367 : Data.Span sample.Cover 367 368 := by
  apply Data.Span.one
  exact Data.toCover sample 367 459 pair_367_367 (by decide +kernel)
theorem line_368 : Data.Span sample.Cover 368 369 := by
  apply Data.Span.one
  exact Data.toCover sample 368 459 pair_368_368 (by decide +kernel)
theorem line_369 : Data.Span sample.Cover 369 370 := by
  apply Data.Span.one
  exact Data.toCover sample 369 458 pair_369_369 (by decide +kernel)
theorem line_370 : Data.Span sample.Cover 370 371 := by
  apply Data.Span.one
  exact Data.toCover sample 370 458 pair_370_370 (by decide +kernel)
theorem line_371 : Data.Span sample.Cover 371 372 := by
  apply Data.Span.one
  exact Data.toCover sample 371 458 pair_371_371 (by decide +kernel)
theorem line_372 : Data.Span sample.Cover 372 373 := by
  apply Data.Span.one
  exact Data.toCover sample 372 458 pair_372_372 (by decide +kernel)
theorem line_373 : Data.Span sample.Cover 373 374 := by
  apply Data.Span.one
  exact Data.toCover sample 373 458 pair_373_373 (by decide +kernel)
theorem line_374 : Data.Span sample.Cover 374 375 := by
  apply Data.Span.one
  exact Data.toCover sample 374 458 pair_374_374 (by decide +kernel)
theorem line_375 : Data.Span sample.Cover 375 376 := by
  apply Data.Span.one
  exact Data.toCover sample 375 458 pair_375_375 (by decide +kernel)
theorem line_376 : Data.Span sample.Cover 376 377 := by
  apply Data.Span.one
  exact Data.toCover sample 376 458 pair_376_376 (by decide +kernel)
theorem line_377 : Data.Span sample.Cover 377 378 := by
  apply Data.Span.one
  exact Data.toCover sample 377 457 pair_377_377 (by decide +kernel)
theorem line_378 : Data.Span sample.Cover 378 379 := by
  apply Data.Span.one
  exact Data.toCover sample 378 456 pair_378_378 (by decide +kernel)
theorem line_379 : Data.Span sample.Cover 379 380 := by
  apply Data.Span.one
  exact Data.toCover sample 379 455 pair_379_379 (by decide +kernel)
theorem line_380 : Data.Span sample.Cover 380 381 := by
  apply Data.Span.one
  exact Data.toCover sample 380 454 pair_380_380 (by decide +kernel)
theorem line_381 : Data.Span sample.Cover 381 382 := by
  apply Data.Span.one
  exact Data.toCover sample 381 452 pair_381_381 (by decide +kernel)
theorem line_382 : Data.Span sample.Cover 382 383 := by
  apply Data.Span.one
  exact Data.toCover sample 382 452 pair_382_382 (by decide +kernel)
theorem line_383 : Data.Span sample.Cover 383 384 := by
  apply Data.Span.one
  exact Data.toCover sample 383 452 pair_383_383 (by decide +kernel)
theorem line_384 : Data.Span sample.Cover 384 385 := by
  apply Data.Span.one
  exact Data.toCover sample 384 452 pair_384_384 (by decide +kernel)
theorem line_385 : Data.Span sample.Cover 385 386 := by
  apply Data.Span.one
  exact Data.toCover sample 385 451 pair_385_385 (by decide +kernel)
theorem line_386 : Data.Span sample.Cover 386 387 := by
  apply Data.Span.one
  exact Data.toCover sample 386 450 pair_386_386 (by decide +kernel)
theorem line_387 : Data.Span sample.Cover 387 388 := by
  apply Data.Span.one
  exact Data.toCover sample 387 449 pair_387_387 (by decide +kernel)
theorem line_388 : Data.Span sample.Cover 388 389 := by
  apply Data.Span.one
  exact Data.toCover sample 388 448 pair_388_388 (by decide +kernel)
theorem line_389 : Data.Span sample.Cover 389 390 := by
  apply Data.Span.one
  exact Data.toCover sample 389 448 pair_389_389 (by decide +kernel)
theorem line_390 : Data.Span sample.Cover 390 391 := by
  apply Data.Span.one
  exact Data.toCover sample 390 442 pair_390_390 (by decide +kernel)
theorem line_391 : Data.Span sample.Cover 391 392 := by
  apply Data.Span.one
  exact Data.toCover sample 391 441 pair_391_391 (by decide +kernel)
theorem line_392 : Data.Span sample.Cover 392 393 := by
  apply Data.Span.one
  exact Data.toCover sample 392 441 pair_392_392 (by decide +kernel)
theorem line_393 : Data.Span sample.Cover 393 394 := by
  apply Data.Span.one
  exact Data.toCover sample 393 440 pair_393_393 (by decide +kernel)
theorem line_394 : Data.Span sample.Cover 394 395 := by
  apply Data.Span.one
  exact Data.toCover sample 394 438 pair_394_394 (by decide +kernel)
theorem line_395 : Data.Span sample.Cover 395 396 := by
  apply Data.Span.one
  exact Data.toCover sample 395 437 pair_395_395 (by decide +kernel)
theorem line_396 : Data.Span sample.Cover 396 397 := by
  apply Data.Span.one
  exact Data.toCover sample 396 436 pair_396_396 (by decide +kernel)
theorem line_397 : Data.Span sample.Cover 397 398 := by
  apply Data.Span.one
  exact Data.toCover sample 397 435 pair_397_397 (by decide +kernel)
theorem line_398 : Data.Span sample.Cover 398 399 := by
  apply Data.Span.one
  exact Data.toCover sample 398 435 pair_398_398 (by decide +kernel)
theorem line_399 : Data.Span sample.Cover 399 400 := by
  apply Data.Span.one
  exact Data.toCover sample 399 435 pair_399_399 (by decide +kernel)
theorem line_400 : Data.Span sample.Cover 400 401 := by
  apply Data.Span.one
  exact Data.toCover sample 400 435 pair_400_400 (by decide +kernel)
theorem line_401 : Data.Span sample.Cover 401 402 := by
  apply Data.Span.one
  exact Data.toCover sample 401 435 pair_401_401 (by decide +kernel)
theorem line_402 : Data.Span sample.Cover 402 403 := by
  apply Data.Span.one
  exact Data.toCover sample 402 434 pair_402_402 (by decide +kernel)
theorem line_403 : Data.Span sample.Cover 403 404 := by
  apply Data.Span.one
  exact Data.toCover sample 403 434 pair_403_403 (by decide +kernel)
theorem line_404 : Data.Span sample.Cover 404 405 := by
  apply Data.Span.one
  exact Data.toCover sample 404 434 pair_404_404 (by decide +kernel)
theorem line_405 : Data.Span sample.Cover 405 406 := by
  apply Data.Span.one
  exact Data.toCover sample 405 434 pair_405_405 (by decide +kernel)
theorem line_406 : Data.Span sample.Cover 406 407 := by
  apply Data.Span.one
  exact Data.toCover sample 406 433 pair_406_406 (by decide +kernel)
theorem line_407 : Data.Span sample.Cover 407 408 := by
  apply Data.Span.one
  exact Data.toCover sample 407 431 pair_407_407 (by decide +kernel)
theorem line_408 : Data.Span sample.Cover 408 409 := by
  apply Data.Span.one
  exact Data.toCover sample 408 430 pair_408_408 (by decide +kernel)
theorem line_409 : Data.Span sample.Cover 409 410 := by
  apply Data.Span.one
  exact Data.toCover sample 409 427 pair_409_409 (by decide +kernel)
theorem line_410 : Data.Span sample.Cover 410 411 := by
  apply Data.Span.one
  exact Data.toCover sample 410 427 pair_410_410 (by decide +kernel)
theorem line_411 : Data.Span sample.Cover 411 412 := by
  apply Data.Span.one
  exact Data.toCover sample 411 427 pair_411_411 (by decide +kernel)
theorem line_412 : Data.Span sample.Cover 412 413 := by
  apply Data.Span.one
  exact Data.toCover sample 412 425 pair_412_412 (by decide +kernel)
theorem line_413 : Data.Span sample.Cover 413 414 := by
  apply Data.Span.one
  exact Data.toCover sample 413 424 pair_413_413 (by decide +kernel)
theorem line_414 : Data.Span sample.Cover 414 415 := by
  apply Data.Span.one
  exact Data.toCover sample 414 423 pair_414_414 (by decide +kernel)
theorem line_415 : Data.Span sample.Cover 415 416 := by
  apply Data.Span.one
  exact Data.toCover sample 415 423 pair_415_415 (by decide +kernel)
theorem line_416 : Data.Span sample.Cover 416 417 := by
  apply Data.Span.one
  exact Data.toCover sample 416 423 pair_416_416 (by decide +kernel)
theorem line_417 : Data.Span sample.Cover 417 418 := by
  apply Data.Span.one
  exact Data.toCover sample 417 421 pair_417_417 (by decide +kernel)
theorem line_418 : Data.Span sample.Cover 418 419 := by
  apply Data.Span.one
  exact Data.toCover sample 418 421 pair_418_418 (by decide +kernel)
theorem line_419 : Data.Span sample.Cover 419 420 := by
  apply Data.Span.one
  exact Data.toCover sample 419 421 pair_419_419 (by decide +kernel)
theorem line_420 : Data.Span sample.Cover 420 421 := by
  apply Data.Span.one
  exact Data.toCover sample 420 421 pair_420_420 (by decide +kernel)
theorem verified : sample.valid := by
  refine ⟨sane_all,421,by decide +kernel,by decide +kernel,?_⟩
  exact (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_0 (Data.Span.join line_1 line_2)) (Data.Span.join line_3 (Data.Span.join line_4 line_5))) (Data.Span.join (Data.Span.join line_6 (Data.Span.join line_7 line_8)) (Data.Span.join (Data.Span.join line_9 line_10) (Data.Span.join line_11 line_12)))) (Data.Span.join (Data.Span.join (Data.Span.join line_13 (Data.Span.join line_14 line_15)) (Data.Span.join line_16 (Data.Span.join line_17 line_18))) (Data.Span.join (Data.Span.join line_19 (Data.Span.join line_20 line_21)) (Data.Span.join (Data.Span.join line_22 line_23) (Data.Span.join line_24 line_25))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_26 (Data.Span.join line_27 line_28)) (Data.Span.join line_29 (Data.Span.join line_30 line_31))) (Data.Span.join (Data.Span.join line_32 (Data.Span.join line_33 line_34)) (Data.Span.join (Data.Span.join line_35 line_36) (Data.Span.join line_37 line_38)))) (Data.Span.join (Data.Span.join (Data.Span.join line_39 (Data.Span.join line_40 line_41)) (Data.Span.join line_42 (Data.Span.join line_43 line_44))) (Data.Span.join (Data.Span.join line_45 (Data.Span.join line_46 line_47)) (Data.Span.join (Data.Span.join line_48 line_49) (Data.Span.join line_50 line_51)))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_52 (Data.Span.join line_53 line_54)) (Data.Span.join line_55 (Data.Span.join line_56 line_57))) (Data.Span.join (Data.Span.join line_58 (Data.Span.join line_59 line_60)) (Data.Span.join (Data.Span.join line_61 line_62) (Data.Span.join line_63 line_64)))) (Data.Span.join (Data.Span.join (Data.Span.join line_65 (Data.Span.join line_66 line_67)) (Data.Span.join line_68 (Data.Span.join line_69 line_70))) (Data.Span.join (Data.Span.join line_71 (Data.Span.join line_72 line_73)) (Data.Span.join (Data.Span.join line_74 line_75) (Data.Span.join line_76 line_77))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_78 (Data.Span.join line_79 line_80)) (Data.Span.join line_81 (Data.Span.join line_82 line_83))) (Data.Span.join (Data.Span.join line_84 (Data.Span.join line_85 line_86)) (Data.Span.join (Data.Span.join line_87 line_88) (Data.Span.join line_89 line_90)))) (Data.Span.join (Data.Span.join (Data.Span.join line_91 (Data.Span.join line_92 line_93)) (Data.Span.join (Data.Span.join line_94 line_95) (Data.Span.join line_96 line_97))) (Data.Span.join (Data.Span.join line_98 (Data.Span.join line_99 line_100)) (Data.Span.join (Data.Span.join line_101 line_102) (Data.Span.join line_103 line_104))))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_105 (Data.Span.join line_106 line_107)) (Data.Span.join line_108 (Data.Span.join line_109 line_110))) (Data.Span.join (Data.Span.join line_111 (Data.Span.join line_112 line_113)) (Data.Span.join (Data.Span.join line_114 line_115) (Data.Span.join line_116 line_117)))) (Data.Span.join (Data.Span.join (Data.Span.join line_118 (Data.Span.join line_119 line_120)) (Data.Span.join line_121 (Data.Span.join line_122 line_123))) (Data.Span.join (Data.Span.join line_124 (Data.Span.join line_125 line_126)) (Data.Span.join (Data.Span.join line_127 line_128) (Data.Span.join line_129 line_130))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_131 (Data.Span.join line_132 line_133)) (Data.Span.join line_134 (Data.Span.join line_135 line_136))) (Data.Span.join (Data.Span.join line_137 (Data.Span.join line_138 line_139)) (Data.Span.join (Data.Span.join line_140 line_141) (Data.Span.join line_142 line_143)))) (Data.Span.join (Data.Span.join (Data.Span.join line_144 (Data.Span.join line_145 line_146)) (Data.Span.join line_147 (Data.Span.join line_148 line_149))) (Data.Span.join (Data.Span.join line_150 (Data.Span.join line_151 line_152)) (Data.Span.join (Data.Span.join line_153 line_154) (Data.Span.join line_155 line_156)))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_157 (Data.Span.join line_158 line_159)) (Data.Span.join line_160 (Data.Span.join line_161 line_162))) (Data.Span.join (Data.Span.join line_163 (Data.Span.join line_164 line_165)) (Data.Span.join (Data.Span.join line_166 line_167) (Data.Span.join line_168 line_169)))) (Data.Span.join (Data.Span.join (Data.Span.join line_170 (Data.Span.join line_171 line_172)) (Data.Span.join line_173 (Data.Span.join line_174 line_175))) (Data.Span.join (Data.Span.join line_176 (Data.Span.join line_177 line_178)) (Data.Span.join (Data.Span.join line_179 line_180) (Data.Span.join line_181 line_182))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_183 (Data.Span.join line_184 line_185)) (Data.Span.join line_186 (Data.Span.join line_187 line_188))) (Data.Span.join (Data.Span.join line_189 (Data.Span.join line_190 line_191)) (Data.Span.join (Data.Span.join line_192 line_193) (Data.Span.join line_194 line_195)))) (Data.Span.join (Data.Span.join (Data.Span.join line_196 (Data.Span.join line_197 line_198)) (Data.Span.join (Data.Span.join line_199 line_200) (Data.Span.join line_201 line_202))) (Data.Span.join (Data.Span.join line_203 (Data.Span.join line_204 line_205)) (Data.Span.join (Data.Span.join line_206 line_207) (Data.Span.join line_208 line_209)))))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_210 (Data.Span.join line_211 line_212)) (Data.Span.join line_213 (Data.Span.join line_214 line_215))) (Data.Span.join (Data.Span.join line_216 (Data.Span.join line_217 line_218)) (Data.Span.join (Data.Span.join line_219 line_220) (Data.Span.join line_221 line_222)))) (Data.Span.join (Data.Span.join (Data.Span.join line_223 (Data.Span.join line_224 line_225)) (Data.Span.join line_226 (Data.Span.join line_227 line_228))) (Data.Span.join (Data.Span.join line_229 (Data.Span.join line_230 line_231)) (Data.Span.join (Data.Span.join line_232 line_233) (Data.Span.join line_234 line_235))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_236 (Data.Span.join line_237 line_238)) (Data.Span.join line_239 (Data.Span.join line_240 line_241))) (Data.Span.join (Data.Span.join line_242 (Data.Span.join line_243 line_244)) (Data.Span.join (Data.Span.join line_245 line_246) (Data.Span.join line_247 line_248)))) (Data.Span.join (Data.Span.join (Data.Span.join line_249 (Data.Span.join line_250 line_251)) (Data.Span.join line_252 (Data.Span.join line_253 line_254))) (Data.Span.join (Data.Span.join line_255 (Data.Span.join line_256 line_257)) (Data.Span.join (Data.Span.join line_258 line_259) (Data.Span.join line_260 line_261)))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_262 (Data.Span.join line_263 line_264)) (Data.Span.join line_265 (Data.Span.join line_266 line_267))) (Data.Span.join (Data.Span.join line_268 (Data.Span.join line_269 line_270)) (Data.Span.join (Data.Span.join line_271 line_272) (Data.Span.join line_273 line_274)))) (Data.Span.join (Data.Span.join (Data.Span.join line_275 (Data.Span.join line_276 line_277)) (Data.Span.join line_278 (Data.Span.join line_279 line_280))) (Data.Span.join (Data.Span.join line_281 (Data.Span.join line_282 line_283)) (Data.Span.join (Data.Span.join line_284 line_285) (Data.Span.join line_286 line_287))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_288 (Data.Span.join line_289 line_290)) (Data.Span.join line_291 (Data.Span.join line_292 line_293))) (Data.Span.join (Data.Span.join line_294 (Data.Span.join line_295 line_296)) (Data.Span.join (Data.Span.join line_297 line_298) (Data.Span.join line_299 line_300)))) (Data.Span.join (Data.Span.join (Data.Span.join line_301 (Data.Span.join line_302 line_303)) (Data.Span.join (Data.Span.join line_304 line_305) (Data.Span.join line_306 line_307))) (Data.Span.join (Data.Span.join line_308 (Data.Span.join line_309 line_310)) (Data.Span.join (Data.Span.join line_311 line_312) (Data.Span.join line_313 line_314))))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_315 (Data.Span.join line_316 line_317)) (Data.Span.join line_318 (Data.Span.join line_319 line_320))) (Data.Span.join (Data.Span.join line_321 (Data.Span.join line_322 line_323)) (Data.Span.join (Data.Span.join line_324 line_325) (Data.Span.join line_326 line_327)))) (Data.Span.join (Data.Span.join (Data.Span.join line_328 (Data.Span.join line_329 line_330)) (Data.Span.join line_331 (Data.Span.join line_332 line_333))) (Data.Span.join (Data.Span.join line_334 (Data.Span.join line_335 line_336)) (Data.Span.join (Data.Span.join line_337 line_338) (Data.Span.join line_339 line_340))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_341 (Data.Span.join line_342 line_343)) (Data.Span.join line_344 (Data.Span.join line_345 line_346))) (Data.Span.join (Data.Span.join line_347 (Data.Span.join line_348 line_349)) (Data.Span.join (Data.Span.join line_350 line_351) (Data.Span.join line_352 line_353)))) (Data.Span.join (Data.Span.join (Data.Span.join line_354 (Data.Span.join line_355 line_356)) (Data.Span.join (Data.Span.join line_357 line_358) (Data.Span.join line_359 line_360))) (Data.Span.join (Data.Span.join line_361 (Data.Span.join line_362 line_363)) (Data.Span.join (Data.Span.join line_364 line_365) (Data.Span.join line_366 line_367)))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_368 (Data.Span.join line_369 line_370)) (Data.Span.join line_371 (Data.Span.join line_372 line_373))) (Data.Span.join (Data.Span.join line_374 (Data.Span.join line_375 line_376)) (Data.Span.join (Data.Span.join line_377 line_378) (Data.Span.join line_379 line_380)))) (Data.Span.join (Data.Span.join (Data.Span.join line_381 (Data.Span.join line_382 line_383)) (Data.Span.join line_384 (Data.Span.join line_385 line_386))) (Data.Span.join (Data.Span.join line_387 (Data.Span.join line_388 line_389)) (Data.Span.join (Data.Span.join line_390 line_391) (Data.Span.join line_392 line_393))))) (Data.Span.join (Data.Span.join (Data.Span.join (Data.Span.join line_394 (Data.Span.join line_395 line_396)) (Data.Span.join line_397 (Data.Span.join line_398 line_399))) (Data.Span.join (Data.Span.join line_400 (Data.Span.join line_401 line_402)) (Data.Span.join (Data.Span.join line_403 line_404) (Data.Span.join line_405 line_406)))) (Data.Span.join (Data.Span.join (Data.Span.join line_407 (Data.Span.join line_408 line_409)) (Data.Span.join (Data.Span.join line_410 line_411) (Data.Span.join line_412 line_413))) (Data.Span.join (Data.Span.join line_414 (Data.Span.join line_415 line_416)) (Data.Span.join (Data.Span.join line_417 line_418) (Data.Span.join line_419 line_420)))))))))

theorem sample_bound : ENNReal.ofReal (12851202000 / 20000000000) ≤ W 3 := by
  have H := Data.make_sample verified (by decide +kernel)
  have he := H.lower (m := 483729408) (by decide)
  have hz : sample.Z 0 = 9563982517 := by decide +kernel
  have hm : sample.Z 483729408 = -3287219483 := by decide +kernel
  have hb : sample.B = 10000000000 := rfl
  rw [Data.sample_eq le_rfl, Data.sample_eq (by decide : (0:ℤ) ≤ 483729408),hb,
    show (0:ℤ).toNat = 0 by rfl,show (483729408:ℤ).toNat = 483729408 by rfl,hz,hm] at he
  norm_num at he ⊢
  exact he.trans (WStar_le_W 3)

theorem lower_bound : ENNReal.ofReal (64256/100000) < W 3 :=
  lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) sample_bound

end Whitney.Maximum.Lower
