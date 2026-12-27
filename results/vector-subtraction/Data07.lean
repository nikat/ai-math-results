import Data11
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board7 : Tree := candidate! 7
prove_batches verified7 using (testAll 7 board7) from 0 to 52 step 8
theorem values7 : corners 7 board7 = true := by decide +kernel

end Grundy.Pack
