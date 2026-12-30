import WhitneyLean
import WhitneyWork.IntervalTestSplit
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arith17_other : other 17 sheet17 = true := by decide +kernel
theorem arith17_strip0 : stripCheck 17 sheet17 0 (sheet17.strips[0]'(by decide)) = true := by decide +kernel
theorem arith17_strip1 : stripCheck 17 sheet17 (sheet17.strips[0]'(by decide)).d (sheet17.strips[1]'(by decide)) = true := by decide +kernel
theorem arith17_strip2 : stripCheck 17 sheet17 (sheet17.strips[1]'(by decide)).d (sheet17.strips[2]'(by decide)) = true := by decide +kernel
theorem arith17_strip3 : stripCheck 17 sheet17 (sheet17.strips[2]'(by decide)).d (sheet17.strips[3]'(by decide)) = true := by decide +kernel
theorem arith17_strip4 : stripCheck 17 sheet17 (sheet17.strips[3]'(by decide)).d (sheet17.strips[4]'(by decide)) = true := by decide +kernel
theorem arith17_strip5 : stripCheck 17 sheet17 (sheet17.strips[4]'(by decide)).d (sheet17.strips[5]'(by decide)) = true := by decide +kernel
theorem arith17_strip6 : stripCheck 17 sheet17 (sheet17.strips[5]'(by decide)).d (sheet17.strips[6]'(by decide)) = true := by decide +kernel
theorem arith17_strip7 : stripCheck 17 sheet17 (sheet17.strips[6]'(by decide)).d (sheet17.strips[7]'(by decide)) = true := by decide +kernel
theorem arith17_strip8 : stripCheck 17 sheet17 (sheet17.strips[7]'(by decide)).d (sheet17.strips[8]'(by decide)) = true := by decide +kernel
theorem arith17_strip9 : stripCheck 17 sheet17 (sheet17.strips[8]'(by decide)).d (sheet17.strips[9]'(by decide)) = true := by decide +kernel
theorem arith17_strip10 : stripCheck 17 sheet17 (sheet17.strips[9]'(by decide)).d (sheet17.strips[10]'(by decide)) = true := by decide +kernel
theorem arith17_strip11 : stripCheck 17 sheet17 (sheet17.strips[10]'(by decide)).d (sheet17.strips[11]'(by decide)) = true := by decide +kernel
theorem arith17_strip12 : cover 17 sheet17 (sheet17.strips[11]'(by decide)).d [(sheet17.strips[12]'(by decide))] = true := by decide +kernel
end Whitney.Maximum.Flow.Fixed
