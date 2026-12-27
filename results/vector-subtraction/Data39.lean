import Data43
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board39 : Tree := candidate! 39
prove_batches verified39 using (testAll 39 board39) from 0 to 244 step 4
theorem values39 : corners 39 board39 = true := by decide +kernel

end Grundy.Pack
