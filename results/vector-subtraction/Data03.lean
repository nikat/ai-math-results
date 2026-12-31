import Data07
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board3 : Tree := candidate! 3
prove_batches verified3 using (testAll 3 board3) from 0 to 29 step 8
theorem values3 : corners 3 board3 = true := by decide +kernel

end Grundy.Pack
