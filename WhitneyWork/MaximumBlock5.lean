import WhitneyLean
import WhitneyWork.MaximumTable
namespace Whitney.Maximum
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem block_20 : exampleTable.batch 20 = true := by decide +kernel
theorem block_21 : exampleTable.batch 21 = true := by decide +kernel
theorem block_22 : exampleTable.batch 22 = true := by decide +kernel
theorem block_23 : exampleTable.batch 23 = true := by decide +kernel
end Whitney.Maximum
