import WhitneyLean
import WhitneyWork.IntervalTestSplit
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arith17_step0 : (leftCheck 17 sheet17.u (sheet17.knots[0]'(by decide)) ⟨1,sheet17.start,sheet17.start,sheet17.start⟩ && stepCheck 17 sheet17.inputs (sheet17.knots[0]'(by decide)) ⟨1,sheet17.start,sheet17.start,sheet17.start⟩) = true := by decide +kernel
theorem arith17_step3 : (leftCheck 17 sheet17.u (sheet17.knots[3]'(by decide)) (sheet17.knots[2]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[3]'(by decide)) (sheet17.knots[2]'(by decide))) = true := by decide +kernel
theorem arith17_step6 : (leftCheck 17 sheet17.u (sheet17.knots[6]'(by decide)) (sheet17.knots[5]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[6]'(by decide)) (sheet17.knots[5]'(by decide))) = true := by decide +kernel
theorem arith17_step9 : (leftCheck 17 sheet17.u (sheet17.knots[9]'(by decide)) (sheet17.knots[8]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[9]'(by decide)) (sheet17.knots[8]'(by decide))) = true := by decide +kernel
theorem arith17_step12 : (leftCheck 17 sheet17.u (sheet17.knots[12]'(by decide)) (sheet17.knots[11]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[12]'(by decide)) (sheet17.knots[11]'(by decide))) = true := by decide +kernel
theorem arith17_step15 : (leftCheck 17 sheet17.u (sheet17.knots[15]'(by decide)) (sheet17.knots[14]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[15]'(by decide)) (sheet17.knots[14]'(by decide))) = true := by decide +kernel
theorem arith17_step18 : (leftCheck 17 sheet17.u (sheet17.knots[18]'(by decide)) (sheet17.knots[17]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[18]'(by decide)) (sheet17.knots[17]'(by decide))) = true := by decide +kernel
theorem arith17_step21 : (leftCheck 17 sheet17.u (sheet17.knots[21]'(by decide)) (sheet17.knots[20]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[21]'(by decide)) (sheet17.knots[20]'(by decide))) = true := by decide +kernel
theorem arith17_step24 : (leftCheck 17 sheet17.u (sheet17.knots[24]'(by decide)) (sheet17.knots[23]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[24]'(by decide)) (sheet17.knots[23]'(by decide))) = true := by decide +kernel
theorem arith17_step27 : (leftCheck 17 sheet17.u (sheet17.knots[27]'(by decide)) (sheet17.knots[26]'(by decide)) && stepCheck 17 sheet17.inputs (sheet17.knots[27]'(by decide)) (sheet17.knots[26]'(by decide))) = true := by decide +kernel
theorem arith17_step30 : walk 17 sheet17.inputs sheet17.u (sheet17.knots[29]'(by decide)) [(sheet17.knots[30]'(by decide))] = true := by decide +kernel
end Whitney.Maximum.Flow.Fixed
