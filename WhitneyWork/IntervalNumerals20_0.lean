import WhitneyLean
import WhitneyWork.IntervalTestSplit
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arith20_step0 : (leftCheck 20 sheet20.u (sheet20.knots[0]'(by decide)) ⟨1,sheet20.start,sheet20.start,sheet20.start⟩ && stepCheck 20 sheet20.inputs (sheet20.knots[0]'(by decide)) ⟨1,sheet20.start,sheet20.start,sheet20.start⟩) = true := by decide +kernel
theorem arith20_step3 : (leftCheck 20 sheet20.u (sheet20.knots[3]'(by decide)) (sheet20.knots[2]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[3]'(by decide)) (sheet20.knots[2]'(by decide))) = true := by decide +kernel
theorem arith20_step6 : (leftCheck 20 sheet20.u (sheet20.knots[6]'(by decide)) (sheet20.knots[5]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[6]'(by decide)) (sheet20.knots[5]'(by decide))) = true := by decide +kernel
theorem arith20_step9 : (leftCheck 20 sheet20.u (sheet20.knots[9]'(by decide)) (sheet20.knots[8]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[9]'(by decide)) (sheet20.knots[8]'(by decide))) = true := by decide +kernel
theorem arith20_step12 : (leftCheck 20 sheet20.u (sheet20.knots[12]'(by decide)) (sheet20.knots[11]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[12]'(by decide)) (sheet20.knots[11]'(by decide))) = true := by decide +kernel
theorem arith20_step15 : (leftCheck 20 sheet20.u (sheet20.knots[15]'(by decide)) (sheet20.knots[14]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[15]'(by decide)) (sheet20.knots[14]'(by decide))) = true := by decide +kernel
theorem arith20_step18 : (leftCheck 20 sheet20.u (sheet20.knots[18]'(by decide)) (sheet20.knots[17]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[18]'(by decide)) (sheet20.knots[17]'(by decide))) = true := by decide +kernel
theorem arith20_step21 : (leftCheck 20 sheet20.u (sheet20.knots[21]'(by decide)) (sheet20.knots[20]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[21]'(by decide)) (sheet20.knots[20]'(by decide))) = true := by decide +kernel
theorem arith20_step24 : (leftCheck 20 sheet20.u (sheet20.knots[24]'(by decide)) (sheet20.knots[23]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[24]'(by decide)) (sheet20.knots[23]'(by decide))) = true := by decide +kernel
theorem arith20_step27 : (leftCheck 20 sheet20.u (sheet20.knots[27]'(by decide)) (sheet20.knots[26]'(by decide)) && stepCheck 20 sheet20.inputs (sheet20.knots[27]'(by decide)) (sheet20.knots[26]'(by decide))) = true := by decide +kernel
end Whitney.Maximum.Flow.Fixed
