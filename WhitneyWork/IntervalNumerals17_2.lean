import WhitneyLean
import WhitneyWork.IntervalTestSplit
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arith17_step2 : (leftCheck 17 sheet17.u (sheet17.knots[2]'(by decide)) (sheet17.knots[1]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[2]'(by decide)) (sheet17.knots[1]'(by decide))) = true := by decide +kernel
theorem arith17_step5 : (leftCheck 17 sheet17.u (sheet17.knots[5]'(by decide)) (sheet17.knots[4]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[5]'(by decide)) (sheet17.knots[4]'(by decide))) = true := by decide +kernel
theorem arith17_step8 : (leftCheck 17 sheet17.u (sheet17.knots[8]'(by decide)) (sheet17.knots[7]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[8]'(by decide)) (sheet17.knots[7]'(by decide))) = true := by decide +kernel
theorem arith17_step11 : (leftCheck 17 sheet17.u (sheet17.knots[11]'(by decide)) (sheet17.knots[10]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[11]'(by decide)) (sheet17.knots[10]'(by decide))) = true := by decide +kernel
theorem arith17_step14 : (leftCheck 17 sheet17.u (sheet17.knots[14]'(by decide)) (sheet17.knots[13]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[14]'(by decide)) (sheet17.knots[13]'(by decide))) = true := by decide +kernel
theorem arith17_step17 : (leftCheck 17 sheet17.u (sheet17.knots[17]'(by decide)) (sheet17.knots[16]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[17]'(by decide)) (sheet17.knots[16]'(by decide))) = true := by decide +kernel
theorem arith17_step20 : (leftCheck 17 sheet17.u (sheet17.knots[20]'(by decide)) (sheet17.knots[19]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[20]'(by decide)) (sheet17.knots[19]'(by decide))) = true := by decide +kernel
theorem arith17_step23 : (leftCheck 17 sheet17.u (sheet17.knots[23]'(by decide)) (sheet17.knots[22]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[23]'(by decide)) (sheet17.knots[22]'(by decide))) = true := by decide +kernel
theorem arith17_step26 : (leftCheck 17 sheet17.u (sheet17.knots[26]'(by decide)) (sheet17.knots[25]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[26]'(by decide)) (sheet17.knots[25]'(by decide))) = true := by decide +kernel
theorem arith17_step29 : (leftCheck 17 sheet17.u (sheet17.knots[29]'(by decide)) (sheet17.knots[28]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[29]'(by decide)) (sheet17.knots[28]'(by decide))) = true := by decide +kernel
end Whitney.Maximum.Flow.Fixed
