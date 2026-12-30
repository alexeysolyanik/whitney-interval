import WhitneyLean
import WhitneyWork.IntervalTestSplit
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arith19_step0 : (leftCheck 19 sheet19.u (sheet19.knots[0]'(by decide)) ⟨1,sheet19.start,sheet19.start,sheet19.start⟩ && stepCheck 19 sheet19.inputs (sheet19.knots[0]'(by decide)) ⟨1,sheet19.start,sheet19.start,sheet19.start⟩) = true := by decide +kernel
theorem arith19_step3 : (leftCheck 19 sheet19.u (sheet19.knots[3]'(by decide)) (sheet19.knots[2]'(by decide)) && stepCheck 19 sheet19.inputs (sheet19.knots[3]'(by decide)) (sheet19.knots[2]'(by decide))) = true := by decide +kernel
theorem arith19_step6 : (leftCheck 19 sheet19.u (sheet19.knots[6]'(by decide)) (sheet19.knots[5]'(by decide)) && stepCheck 19 sheet19.inputs (sheet19.knots[6]'(by decide)) (sheet19.knots[5]'(by decide))) = true := by decide +kernel
theorem arith19_step9 : (leftCheck 19 sheet19.u (sheet19.knots[9]'(by decide)) (sheet19.knots[8]'(by decide)) && stepCheck 19 sheet19.inputs (sheet19.knots[9]'(by decide)) (sheet19.knots[8]'(by decide))) = true := by decide +kernel
theorem arith19_step12 : (leftCheck 19 sheet19.u (sheet19.knots[12]'(by decide)) (sheet19.knots[11]'(by decide)) && stepCheck 19 sheet19.inputs (sheet19.knots[12]'(by decide)) (sheet19.knots[11]'(by decide))) = true := by decide +kernel
theorem arith19_step15 : (leftCheck 19 sheet19.u (sheet19.knots[15]'(by decide)) (sheet19.knots[14]'(by decide)) && stepCheck 19 sheet19.inputs (sheet19.knots[15]'(by decide)) (sheet19.knots[14]'(by decide))) = true := by decide +kernel
theorem arith19_step18 : (leftCheck 19 sheet19.u (sheet19.knots[18]'(by decide)) (sheet19.knots[17]'(by decide)) && stepCheck 19 sheet19.inputs (sheet19.knots[18]'(by decide)) (sheet19.knots[17]'(by decide))) = true := by decide +kernel
theorem arith19_step21 : (leftCheck 19 sheet19.u (sheet19.knots[21]'(by decide)) (sheet19.knots[20]'(by decide)) && stepCheck 19 sheet19.inputs (sheet19.knots[21]'(by decide)) (sheet19.knots[20]'(by decide))) = true := by decide +kernel
theorem arith19_step24 : (leftCheck 19 sheet19.u (sheet19.knots[24]'(by decide)) (sheet19.knots[23]'(by decide)) && stepCheck 19 sheet19.inputs (sheet19.knots[24]'(by decide)) (sheet19.knots[23]'(by decide))) = true := by decide +kernel
theorem arith19_step27 : (leftCheck 19 sheet19.u (sheet19.knots[27]'(by decide)) (sheet19.knots[26]'(by decide)) && stepCheck 19 sheet19.inputs (sheet19.knots[27]'(by decide)) (sheet19.knots[26]'(by decide))) = true := by decide +kernel
theorem arith19_step30 : walk 19 sheet19.inputs sheet19.u (sheet19.knots[29]'(by decide)) [(sheet19.knots[30]'(by decide))] = true := by decide +kernel
end Whitney.Maximum.Flow.Fixed
