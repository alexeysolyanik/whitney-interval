import WhitneyLean
import WhitneyWork.IntervalTestSplit
namespace Whitney.Maximum.Flow.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem arith20_other : other 20 sheet20 = true := by decide +kernel
theorem arith20_strip0 : stripCheck 20 sheet20 0 (sheet20.strips[0]'(by decide)) = true := by decide +kernel
theorem arith20_strip1 : stripCheck 20 sheet20 (sheet20.strips[0]'(by decide)).d (sheet20.strips[1]'(by decide)) = true := by decide +kernel
theorem arith20_strip2 : stripCheck 20 sheet20 (sheet20.strips[1]'(by decide)).d (sheet20.strips[2]'(by decide)) = true := by decide +kernel
theorem arith20_strip3 : stripCheck 20 sheet20 (sheet20.strips[2]'(by decide)).d (sheet20.strips[3]'(by decide)) = true := by decide +kernel
theorem arith20_strip4 : stripCheck 20 sheet20 (sheet20.strips[3]'(by decide)).d (sheet20.strips[4]'(by decide)) = true := by decide +kernel
theorem arith20_strip5 : stripCheck 20 sheet20 (sheet20.strips[4]'(by decide)).d (sheet20.strips[5]'(by decide)) = true := by decide +kernel
theorem arith20_strip6 : stripCheck 20 sheet20 (sheet20.strips[5]'(by decide)).d (sheet20.strips[6]'(by decide)) = true := by decide +kernel
theorem arith20_strip7 : stripCheck 20 sheet20 (sheet20.strips[6]'(by decide)).d (sheet20.strips[7]'(by decide)) = true := by decide +kernel
theorem arith20_strip8 : stripCheck 20 sheet20 (sheet20.strips[7]'(by decide)).d (sheet20.strips[8]'(by decide)) = true := by decide +kernel
theorem arith20_strip9 : stripCheck 20 sheet20 (sheet20.strips[8]'(by decide)).d (sheet20.strips[9]'(by decide)) = true := by decide +kernel
theorem arith20_strip10 : stripCheck 20 sheet20 (sheet20.strips[9]'(by decide)).d (sheet20.strips[10]'(by decide)) = true := by decide +kernel
theorem arith20_strip11 : stripCheck 20 sheet20 (sheet20.strips[10]'(by decide)).d (sheet20.strips[11]'(by decide)) = true := by decide +kernel
theorem arith20_strip12 : cover 20 sheet20 (sheet20.strips[11]'(by decide)).d [(sheet20.strips[12]'(by decide))] = true := by decide +kernel
end Whitney.Maximum.Flow.Fixed
