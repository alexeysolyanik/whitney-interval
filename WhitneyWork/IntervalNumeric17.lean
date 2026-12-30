import WhitneyLean
import WhitneyWork.IntervalNumerals17_0
import WhitneyWork.IntervalNumerals17_1
import WhitneyWork.IntervalNumerals17_2
import WhitneyWork.IntervalNumerals17_3
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arithmetic17 : arithmetic 17 = true :=
  test_split arith17_other
    (walk_cons arith17_step0 (walk_cons arith17_step1 (walk_cons arith17_step2 (walk_cons arith17_step3 (walk_cons arith17_step4 (walk_cons arith17_step5 (walk_cons arith17_step6 (walk_cons arith17_step7 (walk_cons arith17_step8 (walk_cons arith17_step9 (walk_cons arith17_step10 (walk_cons arith17_step11 (walk_cons arith17_step12 (walk_cons arith17_step13 (walk_cons arith17_step14 (walk_cons arith17_step15 (walk_cons arith17_step16 (walk_cons arith17_step17 (walk_cons arith17_step18 (walk_cons arith17_step19 (walk_cons arith17_step20 (walk_cons arith17_step21 (walk_cons arith17_step22 (walk_cons arith17_step23 (walk_cons arith17_step24 (walk_cons arith17_step25 (walk_cons arith17_step26 (walk_cons arith17_step27 (walk_cons arith17_step28 (walk_cons arith17_step29 arith17_step30))))))))))))))))))))))))))))))
    (cover_cons arith17_strip0 (cover_cons arith17_strip1 (cover_cons arith17_strip2 (cover_cons arith17_strip3 (cover_cons arith17_strip4 (cover_cons arith17_strip5 (cover_cons arith17_strip6 (cover_cons arith17_strip7 (cover_cons arith17_strip8 (cover_cons arith17_strip9 (cover_cons arith17_strip10 (cover_cons arith17_strip11 arith17_strip12))))))))))))
theorem order17 (h : integrals 17) : W 17 ≤ ENNReal.ofReal (642124/1000000) :=
  one_order (by decide) h arithmetic17
end Whitney.Maximum.Flow.Fixed
