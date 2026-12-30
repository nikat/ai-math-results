import Data19
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board15 : Tree := candidate! 15
prove_batches verified15 using (testAll 15 board15) from 0 to 101 step 8
theorem values15 : corners 15 board15 = true := by decide +kernel

end Grundy.Pack
