import WhitneyLean
import WhitneyWork.MaximumTable
namespace Whitney.Maximum
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem block_0 : exampleTable.batch 0 = true := by decide +kernel
theorem block_1 : exampleTable.batch 1 = true := by decide +kernel
theorem block_2 : exampleTable.batch 2 = true := by decide +kernel
theorem block_3 : exampleTable.batch 3 = true := by decide +kernel
end Whitney.Maximum
