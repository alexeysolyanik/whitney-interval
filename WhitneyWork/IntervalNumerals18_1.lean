import WhitneyLean
import WhitneyWork.IntervalTestSplit
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arith18_step1 : (leftCheck 18 sheet18.u (sheet18.knots[1]'(by decide)) (sheet18.knots[0]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[1]'(by decide)) (sheet18.knots[0]'(by decide))) = true := by decide +kernel
theorem arith18_step4 : (leftCheck 18 sheet18.u (sheet18.knots[4]'(by decide)) (sheet18.knots[3]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[4]'(by decide)) (sheet18.knots[3]'(by decide))) = true := by decide +kernel
theorem arith18_step7 : (leftCheck 18 sheet18.u (sheet18.knots[7]'(by decide)) (sheet18.knots[6]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[7]'(by decide)) (sheet18.knots[6]'(by decide))) = true := by decide +kernel
theorem arith18_step10 : (leftCheck 18 sheet18.u (sheet18.knots[10]'(by decide)) (sheet18.knots[9]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[10]'(by decide)) (sheet18.knots[9]'(by decide))) = true := by decide +kernel
theorem arith18_step13 : (leftCheck 18 sheet18.u (sheet18.knots[13]'(by decide)) (sheet18.knots[12]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[13]'(by decide)) (sheet18.knots[12]'(by decide))) = true := by decide +kernel
theorem arith18_step16 : (leftCheck 18 sheet18.u (sheet18.knots[16]'(by decide)) (sheet18.knots[15]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[16]'(by decide)) (sheet18.knots[15]'(by decide))) = true := by decide +kernel
theorem arith18_step19 : (leftCheck 18 sheet18.u (sheet18.knots[19]'(by decide)) (sheet18.knots[18]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[19]'(by decide)) (sheet18.knots[18]'(by decide))) = true := by decide +kernel
theorem arith18_step22 : (leftCheck 18 sheet18.u (sheet18.knots[22]'(by decide)) (sheet18.knots[21]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[22]'(by decide)) (sheet18.knots[21]'(by decide))) = true := by decide +kernel
theorem arith18_step25 : (leftCheck 18 sheet18.u (sheet18.knots[25]'(by decide)) (sheet18.knots[24]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[25]'(by decide)) (sheet18.knots[24]'(by decide))) = true := by decide +kernel
theorem arith18_step28 : (leftCheck 18 sheet18.u (sheet18.knots[28]'(by decide)) (sheet18.knots[27]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[28]'(by decide)) (sheet18.knots[27]'(by decide))) = true := by decide +kernel
end Whitney.Maximum.Flow.Fixed
