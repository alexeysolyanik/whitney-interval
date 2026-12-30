import WhitneyLean
import WhitneyWork.MaximumTable
namespace Whitney.Maximum
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem block_12 : exampleTable.batch 12 = true := by decide +kernel
theorem block_13 : exampleTable.batch 13 = true := by decide +kernel
theorem block_14 : exampleTable.batch 14 = true := by decide +kernel
theorem block_15 : exampleTable.batch 15 = true := by decide +kernel
end Whitney.Maximum
