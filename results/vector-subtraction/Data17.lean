import Data21
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board17 : Tree := candidate! 17
prove_batches verified17 using (testAll 17 board17) from 0 to 112 step 8
theorem values17 : corners 17 board17 = true := by decide +kernel

end Grundy.Pack
