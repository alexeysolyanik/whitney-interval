import WhitneyLean
import WhitneyWork.IntervalNumerals18_0
import WhitneyWork.IntervalNumerals18_1
import WhitneyWork.IntervalNumerals18_2
import WhitneyWork.IntervalNumerals18_3
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arithmetic18 : arithmetic 18 = true :=
  test_split arith18_other
    (walk_cons arith18_step0 (walk_cons arith18_step1 (walk_cons arith18_step2 (walk_cons arith18_step3 (walk_cons arith18_step4 (walk_cons arith18_step5 (walk_cons arith18_step6 (walk_cons arith18_step7 (walk_cons arith18_step8 (walk_cons arith18_step9 (walk_cons arith18_step10 (walk_cons arith18_step11 (walk_cons arith18_step12 (walk_cons arith18_step13 (walk_cons arith18_step14 (walk_cons arith18_step15 (walk_cons arith18_step16 (walk_cons arith18_step17 (walk_cons arith18_step18 (walk_cons arith18_step19 (walk_cons arith18_step20 (walk_cons arith18_step21 (walk_cons arith18_step22 (walk_cons arith18_step23 (walk_cons arith18_step24 (walk_cons arith18_step25 (walk_cons arith18_step26 (walk_cons arith18_step27 (walk_cons arith18_step28 (walk_cons arith18_step29 arith18_step30))))))))))))))))))))))))))))))
    (cover_cons arith18_strip0 (cover_cons arith18_strip1 (cover_cons arith18_strip2 (cover_cons arith18_strip3 (cover_cons arith18_strip4 (cover_cons arith18_strip5 (cover_cons arith18_strip6 (cover_cons arith18_strip7 (cover_cons arith18_strip8 (cover_cons arith18_strip9 (cover_cons arith18_strip10 (cover_cons arith18_strip11 arith18_strip12))))))))))))
theorem order18 (h : integrals 18) : W 18 ≤ ENNReal.ofReal (642124/1000000) :=
  one_order (by decide) h arithmetic18
end Whitney.Maximum.Flow.Fixed
