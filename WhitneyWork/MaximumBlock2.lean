import WhitneyLean
import WhitneyWork.MaximumTable
namespace Whitney.Maximum
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem block_8 : exampleTable.batch 8 = true := by decide +kernel
theorem block_9 : exampleTable.batch 9 = true := by decide +kernel
theorem block_10 : exampleTable.batch 10 = true := by decide +kernel
theorem block_11 : exampleTable.batch 11 = true := by decide +kernel
end Whitney.Maximum
