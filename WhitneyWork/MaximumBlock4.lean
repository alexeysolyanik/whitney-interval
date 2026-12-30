import WhitneyLean
import WhitneyWork.MaximumTable
namespace Whitney.Maximum
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem block_16 : exampleTable.batch 16 = true := by decide +kernel
theorem block_17 : exampleTable.batch 17 = true := by decide +kernel
theorem block_18 : exampleTable.batch 18 = true := by decide +kernel
theorem block_19 : exampleTable.batch 19 = true := by decide +kernel
end Whitney.Maximum
