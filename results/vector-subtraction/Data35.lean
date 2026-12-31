import Data39
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board35 : Tree := candidate! 35
prove_batches verified35 using (testAll 35 board35) from 0 to 221 step 8
theorem values35 : corners 35 board35 = true := by decide +kernel

end Grundy.Pack
