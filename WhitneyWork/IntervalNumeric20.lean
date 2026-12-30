import WhitneyLean
import WhitneyWork.IntervalNumerals20_0
import WhitneyWork.IntervalNumerals20_1
import WhitneyWork.IntervalNumerals20_2
import WhitneyWork.IntervalNumerals20_3
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arithmetic20 : arithmetic 20 = true :=
  test_split arith20_other
    (walk_cons arith20_step0 (walk_cons arith20_step1 (walk_cons arith20_step2 (walk_cons arith20_step3 (walk_cons arith20_step4 (walk_cons arith20_step5 (walk_cons arith20_step6 (walk_cons arith20_step7 (walk_cons arith20_step8 (walk_cons arith20_step9 (walk_cons arith20_step10 (walk_cons arith20_step11 (walk_cons arith20_step12 (walk_cons arith20_step13 (walk_cons arith20_step14 (walk_cons arith20_step15 (walk_cons arith20_step16 (walk_cons arith20_step17 (walk_cons arith20_step18 (walk_cons arith20_step19 (walk_cons arith20_step20 (walk_cons arith20_step21 (walk_cons arith20_step22 (walk_cons arith20_step23 (walk_cons arith20_step24 (walk_cons arith20_step25 (walk_cons arith20_step26 (walk_cons arith20_step27 arith20_step28))))))))))))))))))))))))))))
    (cover_cons arith20_strip0 (cover_cons arith20_strip1 (cover_cons arith20_strip2 (cover_cons arith20_strip3 (cover_cons arith20_strip4 (cover_cons arith20_strip5 (cover_cons arith20_strip6 (cover_cons arith20_strip7 (cover_cons arith20_strip8 (cover_cons arith20_strip9 (cover_cons arith20_strip10 (cover_cons arith20_strip11 arith20_strip12))))))))))))
theorem order20 (h : integrals 20) : W 20 ≤ ENNReal.ofReal (642124/1000000) :=
  one_order (by decide) h arithmetic20
end Whitney.Maximum.Flow.Fixed
