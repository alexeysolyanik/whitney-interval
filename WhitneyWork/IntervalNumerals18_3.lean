import WhitneyLean
import WhitneyWork.IntervalTestSplit
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arith18_other : other 18 sheet18 = true := by decide +kernel
theorem arith18_strip0 : stripCheck 18 sheet18 0 (sheet18.strips[0]'(by decide)) = true := by decide +kernel
theorem arith18_strip1 : stripCheck 18 sheet18 (sheet18.strips[0]'(by decide)).d (sheet18.strips[1]'(by decide)) = true := by decide +kernel
theorem arith18_strip2 : stripCheck 18 sheet18 (sheet18.strips[1]'(by decide)).d (sheet18.strips[2]'(by decide)) = true := by decide +kernel
theorem arith18_strip3 : stripCheck 18 sheet18 (sheet18.strips[2]'(by decide)).d (sheet18.strips[3]'(by decide)) = true := by decide +kernel
theorem arith18_strip4 : stripCheck 18 sheet18 (sheet18.strips[3]'(by decide)).d (sheet18.strips[4]'(by decide)) = true := by decide +kernel
theorem arith18_strip5 : stripCheck 18 sheet18 (sheet18.strips[4]'(by decide)).d (sheet18.strips[5]'(by decide)) = true := by decide +kernel
theorem arith18_strip6 : stripCheck 18 sheet18 (sheet18.strips[5]'(by decide)).d (sheet18.strips[6]'(by decide)) = true := by decide +kernel
theorem arith18_strip7 : stripCheck 18 sheet18 (sheet18.strips[6]'(by decide)).d (sheet18.strips[7]'(by decide)) = true := by decide +kernel
theorem arith18_strip8 : stripCheck 18 sheet18 (sheet18.strips[7]'(by decide)).d (sheet18.strips[8]'(by decide)) = true := by decide +kernel
theorem arith18_strip9 : stripCheck 18 sheet18 (sheet18.strips[8]'(by decide)).d (sheet18.strips[9]'(by decide)) = true := by decide +kernel
theorem arith18_strip10 : stripCheck 18 sheet18 (sheet18.strips[9]'(by decide)).d (sheet18.strips[10]'(by decide)) = true := by decide +kernel
theorem arith18_strip11 : stripCheck 18 sheet18 (sheet18.strips[10]'(by decide)).d (sheet18.strips[11]'(by decide)) = true := by decide +kernel
theorem arith18_strip12 : cover 18 sheet18 (sheet18.strips[11]'(by decide)).d [(sheet18.strips[12]'(by decide))] = true := by decide +kernel
end Whitney.Maximum.Flow.Fixed
