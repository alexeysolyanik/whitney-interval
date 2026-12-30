import WhitneyLean
import WhitneyWork.MaximumTable
namespace Whitney.Maximum
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem block_4 : exampleTable.batch 4 = true := by decide +kernel
theorem block_5 : exampleTable.batch 5 = true := by decide +kernel
theorem block_6 : exampleTable.batch 6 = true := by decide +kernel
theorem block_7 : exampleTable.batch 7 = true := by decide +kernel
end Whitney.Maximum
