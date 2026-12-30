import WhitneyLean
import WhitneyWork.IntervalTestSplit
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arith20_step2 : (leftCheck 20 sheet20.u (sheet20.knots[2]'(by decide)) (sheet20.knots[1]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[2]'(by decide)) (sheet20.knots[1]'(by decide))) = true := by decide +kernel
theorem arith20_step5 : (leftCheck 20 sheet20.u (sheet20.knots[5]'(by decide)) (sheet20.knots[4]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[5]'(by decide)) (sheet20.knots[4]'(by decide))) = true := by decide +kernel
theorem arith20_step8 : (leftCheck 20 sheet20.u (sheet20.knots[8]'(by decide)) (sheet20.knots[7]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[8]'(by decide)) (sheet20.knots[7]'(by decide))) = true := by decide +kernel
theorem arith20_step11 : (leftCheck 20 sheet20.u (sheet20.knots[11]'(by decide)) (sheet20.knots[10]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[11]'(by decide)) (sheet20.knots[10]'(by decide))) = true := by decide +kernel
theorem arith20_step14 : (leftCheck 20 sheet20.u (sheet20.knots[14]'(by decide)) (sheet20.knots[13]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[14]'(by decide)) (sheet20.knots[13]'(by decide))) = true := by decide +kernel
theorem arith20_step17 : (leftCheck 20 sheet20.u (sheet20.knots[17]'(by decide)) (sheet20.knots[16]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[17]'(by decide)) (sheet20.knots[16]'(by decide))) = true := by decide +kernel
theorem arith20_step20 : (leftCheck 20 sheet20.u (sheet20.knots[20]'(by decide)) (sheet20.knots[19]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[20]'(by decide)) (sheet20.knots[19]'(by decide))) = true := by decide +kernel
theorem arith20_step23 : (leftCheck 20 sheet20.u (sheet20.knots[23]'(by decide)) (sheet20.knots[22]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[23]'(by decide)) (sheet20.knots[22]'(by decide))) = true := by decide +kernel
theorem arith20_step26 : (leftCheck 20 sheet20.u (sheet20.knots[26]'(by decide)) (sheet20.knots[25]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[26]'(by decide)) (sheet20.knots[25]'(by decide))) = true := by decide +kernel
end Whitney.Maximum.Flow.Fixed
