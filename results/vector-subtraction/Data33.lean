import Data37
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board33 : Tree := candidate! 33
prove_batches verified33 using (testAll 33 board33) from 0 to 209 step 8
theorem values33 : corners 33 board33 = true := by decide +kernel

end Grundy.Pack
