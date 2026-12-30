import WhitneyLean
import WhitneyWork.IntervalTestSplit
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arith18_step0 : (leftCheck 18 sheet18.u (sheet18.knots[0]'(by decide)) ⟨1,sheet18.start,sheet18.start,sheet18.start⟩ && stepCheck 18 sheet18.inputs (sheet18.knots[0]'(by decide)) ⟨1,sheet18.start,sheet18.start,sheet18.start⟩) = true := by decide +kernel
theorem arith18_step3 : (leftCheck 18 sheet18.u (sheet18.knots[3]'(by decide)) (sheet18.knots[2]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[3]'(by decide)) (sheet18.knots[2]'(by decide))) = true := by decide +kernel
theorem arith18_step6 : (leftCheck 18 sheet18.u (sheet18.knots[6]'(by decide)) (sheet18.knots[5]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[6]'(by decide)) (sheet18.knots[5]'(by decide))) = true := by decide +kernel
theorem arith18_step9 : (leftCheck 18 sheet18.u (sheet18.knots[9]'(by decide)) (sheet18.knots[8]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[9]'(by decide)) (sheet18.knots[8]'(by decide))) = true := by decide +kernel
theorem arith18_step12 : (leftCheck 18 sheet18.u (sheet18.knots[12]'(by decide)) (sheet18.knots[11]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[12]'(by decide)) (sheet18.knots[11]'(by decide))) = true := by decide +kernel
theorem arith18_step15 : (leftCheck 18 sheet18.u (sheet18.knots[15]'(by decide)) (sheet18.knots[14]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[15]'(by decide)) (sheet18.knots[14]'(by decide))) = true := by decide +kernel
theorem arith18_step18 : (leftCheck 18 sheet18.u (sheet18.knots[18]'(by decide)) (sheet18.knots[17]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[18]'(by decide)) (sheet18.knots[17]'(by decide))) = true := by decide +kernel
theorem arith18_step21 : (leftCheck 18 sheet18.u (sheet18.knots[21]'(by decide)) (sheet18.knots[20]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[21]'(by decide)) (sheet18.knots[20]'(by decide))) = true := by decide +kernel
theorem arith18_step24 : (leftCheck 18 sheet18.u (sheet18.knots[24]'(by decide)) (sheet18.knots[23]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[24]'(by decide)) (sheet18.knots[23]'(by decide))) = true := by decide +kernel
theorem arith18_step27 : (leftCheck 18 sheet18.u (sheet18.knots[27]'(by decide)) (sheet18.knots[26]'(by decide)) && stepCheck 18 sheet18.inputs (sheet18.knots[27]'(by decide)) (sheet18.knots[26]'(by decide))) = true := by decide +kernel
theorem arith18_step30 : walk 18 sheet18.inputs sheet18.u (sheet18.knots[29]'(by decide)) [(sheet18.knots[30]'(by decide))] = true := by decide +kernel
end Whitney.Maximum.Flow.Fixed
