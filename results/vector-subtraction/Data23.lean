import Data27
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board23 : Tree := candidate! 23
prove_batches verified23 using (testAll 23 board23) from 0 to 149 step 8
theorem values23 : corners 23 board23 = true := by decide +kernel

end Grundy.Pack
