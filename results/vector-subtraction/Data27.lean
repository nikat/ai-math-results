import Data31
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board27 : Tree := candidate! 27
prove_batches verified27 using (testAll 27 board27) from 0 to 172 step 8
theorem values27 : corners 27 board27 = true := by decide +kernel

end Grundy.Pack
