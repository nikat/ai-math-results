import Data41
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board37 : Tree := candidate! 37
prove_batches verified37 using (testAll 37 board37) from 0 to 232 step 4
theorem values37 : corners 37 board37 = true := by decide +kernel

end Grundy.Pack
