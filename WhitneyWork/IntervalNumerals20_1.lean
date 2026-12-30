import WhitneyLean
import WhitneyWork.IntervalTestSplit
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arith20_step1 : (leftCheck 20 sheet20.u (sheet20.knots[1]'(by decide)) (sheet20.knots[0]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[1]'(by decide)) (sheet20.knots[0]'(by decide))) = true := by decide +kernel
theorem arith20_step4 : (leftCheck 20 sheet20.u (sheet20.knots[4]'(by decide)) (sheet20.knots[3]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[4]'(by decide)) (sheet20.knots[3]'(by decide))) = true := by decide +kernel
theorem arith20_step7 : (leftCheck 20 sheet20.u (sheet20.knots[7]'(by decide)) (sheet20.knots[6]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[7]'(by decide)) (sheet20.knots[6]'(by decide))) = true := by decide +kernel
theorem arith20_step10 : (leftCheck 20 sheet20.u (sheet20.knots[10]'(by decide)) (sheet20.knots[9]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[10]'(by decide)) (sheet20.knots[9]'(by decide))) = true := by decide +kernel
theorem arith20_step13 : (leftCheck 20 sheet20.u (sheet20.knots[13]'(by decide)) (sheet20.knots[12]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[13]'(by decide)) (sheet20.knots[12]'(by decide))) = true := by decide +kernel
theorem arith20_step16 : (leftCheck 20 sheet20.u (sheet20.knots[16]'(by decide)) (sheet20.knots[15]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[16]'(by decide)) (sheet20.knots[15]'(by decide))) = true := by decide +kernel
theorem arith20_step19 : (leftCheck 20 sheet20.u (sheet20.knots[19]'(by decide)) (sheet20.knots[18]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[19]'(by decide)) (sheet20.knots[18]'(by decide))) = true := by decide +kernel
theorem arith20_step22 : (leftCheck 20 sheet20.u (sheet20.knots[22]'(by decide)) (sheet20.knots[21]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[22]'(by decide)) (sheet20.knots[21]'(by decide))) = true := by decide +kernel
theorem arith20_step25 : (leftCheck 20 sheet20.u (sheet20.knots[25]'(by decide)) (sheet20.knots[24]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[25]'(by decide)) (sheet20.knots[24]'(by decide))) = true := by decide +kernel
theorem arith20_step28 : walk 20 sheet20.inputs sheet20.u (sheet20.knots[27]'(by decide)) [(sheet20.knots[28]'(by decide))] = true := by decide +kernel
end Whitney.Maximum.Flow.Fixed
