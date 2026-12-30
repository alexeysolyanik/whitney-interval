import WhitneyLean
import WhitneyWork.IntervalTestSplit
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arith19_other : other 19 sheet19 = true := by decide +kernel
theorem arith19_strip0 : stripCheck 19 sheet19 0 (sheet19.strips[0]'(by decide)) = true := by decide +kernel
theorem arith19_strip1 : stripCheck 19 sheet19 (sheet19.strips[0]'(by decide)).d (sheet19.strips[1]'(by decide)) = true := by decide +kernel
theorem arith19_strip2 : stripCheck 19 sheet19 (sheet19.strips[1]'(by decide)).d (sheet19.strips[2]'(by decide)) = true := by decide +kernel
theorem arith19_strip3 : stripCheck 19 sheet19 (sheet19.strips[2]'(by decide)).d (sheet19.strips[3]'(by decide)) = true := by decide +kernel
theorem arith19_strip4 : stripCheck 19 sheet19 (sheet19.strips[3]'(by decide)).d (sheet19.strips[4]'(by decide)) = true := by decide +kernel
theorem arith19_strip5 : stripCheck 19 sheet19 (sheet19.strips[4]'(by decide)).d (sheet19.strips[5]'(by decide)) = true := by decide +kernel
theorem arith19_strip6 : stripCheck 19 sheet19 (sheet19.strips[5]'(by decide)).d (sheet19.strips[6]'(by decide)) = true := by decide +kernel
theorem arith19_strip7 : stripCheck 19 sheet19 (sheet19.strips[6]'(by decide)).d (sheet19.strips[7]'(by decide)) = true := by decide +kernel
theorem arith19_strip8 : stripCheck 19 sheet19 (sheet19.strips[7]'(by decide)).d (sheet19.strips[8]'(by decide)) = true := by decide +kernel
theorem arith19_strip9 : stripCheck 19 sheet19 (sheet19.strips[8]'(by decide)).d (sheet19.strips[9]'(by decide)) = true := by decide +kernel
theorem arith19_strip10 : stripCheck 19 sheet19 (sheet19.strips[9]'(by decide)).d (sheet19.strips[10]'(by decide)) = true := by decide +kernel
theorem arith19_strip11 : stripCheck 19 sheet19 (sheet19.strips[10]'(by decide)).d (sheet19.strips[11]'(by decide)) = true := by decide +kernel
theorem arith19_strip12 : cover 19 sheet19 (sheet19.strips[11]'(by decide)).d [(sheet19.strips[12]'(by decide))] = true := by decide +kernel
end Whitney.Maximum.Flow.Fixed
