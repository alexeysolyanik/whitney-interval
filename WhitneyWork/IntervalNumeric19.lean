import WhitneyLean
import WhitneyWork.IntervalNumerals19_0
import WhitneyWork.IntervalNumerals19_1
import WhitneyWork.IntervalNumerals19_2
import WhitneyWork.IntervalNumerals19_3
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arithmetic19 : arithmetic 19 = true :=
  test_split arith19_other
    (walk_cons arith19_step0 (walk_cons arith19_step1 (walk_cons arith19_step2 (walk_cons arith19_step3 (walk_cons arith19_step4 (walk_cons arith19_step5 (walk_cons arith19_step6 (walk_cons arith19_step7 (walk_cons arith19_step8 (walk_cons arith19_step9 (walk_cons arith19_step10 (walk_cons arith19_step11 (walk_cons arith19_step12 (walk_cons arith19_step13 (walk_cons arith19_step14 (walk_cons arith19_step15 (walk_cons arith19_step16 (walk_cons arith19_step17 (walk_cons arith19_step18 (walk_cons arith19_step19 (walk_cons arith19_step20 (walk_cons arith19_step21 (walk_cons arith19_step22 (walk_cons arith19_step23 (walk_cons arith19_step24 (walk_cons arith19_step25 (walk_cons arith19_step26 (walk_cons arith19_step27 (walk_cons arith19_step28 (walk_cons arith19_step29 arith19_step30))))))))))))))))))))))))))))))
    (cover_cons arith19_strip0 (cover_cons arith19_strip1 (cover_cons arith19_strip2 (cover_cons arith19_strip3 (cover_cons arith19_strip4 (cover_cons arith19_strip5 (cover_cons arith19_strip6 (cover_cons arith19_strip7 (cover_cons arith19_strip8 (cover_cons arith19_strip9 (cover_cons arith19_strip10 (cover_cons arith19_strip11 arith19_strip12))))))))))))
theorem order19 (h : integrals 19) : W 19 ≤ ENNReal.ofReal (642124/1000000) :=
  one_order (by decide) h arithmetic19
end Whitney.Maximum.Flow.Fixed
