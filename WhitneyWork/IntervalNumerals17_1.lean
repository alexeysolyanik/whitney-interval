import WhitneyLean
import WhitneyWork.IntervalTestSplit
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arith17_step1 : (leftCheck 17 sheet17.u (sheet17.knots[1]'(by decide)) (sheet17.knots[0]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[1]'(by decide)) (sheet17.knots[0]'(by decide))) = true := by decide +kernel
theorem arith17_step4 : (leftCheck 17 sheet17.u (sheet17.knots[4]'(by decide)) (sheet17.knots[3]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[4]'(by decide)) (sheet17.knots[3]'(by decide))) = true := by decide +kernel
theorem arith17_step7 : (leftCheck 17 sheet17.u (sheet17.knots[7]'(by decide)) (sheet17.knots[6]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[7]'(by decide)) (sheet17.knots[6]'(by decide))) = true := by decide +kernel
theorem arith17_step10 : (leftCheck 17 sheet17.u (sheet17.knots[10]'(by decide)) (sheet17.knots[9]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[10]'(by decide)) (sheet17.knots[9]'(by decide))) = true := by decide +kernel
theorem arith17_step13 : (leftCheck 17 sheet17.u (sheet17.knots[13]'(by decide)) (sheet17.knots[12]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[13]'(by decide)) (sheet17.knots[12]'(by decide))) = true := by decide +kernel
theorem arith17_step16 : (leftCheck 17 sheet17.u (sheet17.knots[16]'(by decide)) (sheet17.knots[15]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[16]'(by decide)) (sheet17.knots[15]'(by decide))) = true := by decide +kernel
theorem arith17_step19 : (leftCheck 17 sheet17.u (sheet17.knots[19]'(by decide)) (sheet17.knots[18]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[19]'(by decide)) (sheet17.knots[18]'(by decide))) = true := by decide +kernel
theorem arith17_step22 : (leftCheck 17 sheet17.u (sheet17.knots[22]'(by decide)) (sheet17.knots[21]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[22]'(by decide)) (sheet17.knots[21]'(by decide))) = true := by decide +kernel
theorem arith17_step25 : (leftCheck 17 sheet17.u (sheet17.knots[25]'(by decide)) (sheet17.knots[24]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[25]'(by decide)) (sheet17.knots[24]'(by decide))) = true := by decide +kernel
theorem arith17_step28 : (leftCheck 17 sheet17.u (sheet17.knots[28]'(by decide)) (sheet17.knots[27]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[28]'(by decide)) (sheet17.knots[27]'(by decide))) = true := by decide +kernel
end Whitney.Maximum.Flow.Fixed
