import Data17
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board13 : Tree := candidate! 13
prove_batches verified13 using (testAll 13 board13) from 0 to 89 step 8
theorem values13 : corners 13 board13 = true := by decide +kernel

end Grundy.Pack
