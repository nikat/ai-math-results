import Data51
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board47 : Tree := candidate! 47
prove_batches verified47 using (testAll 47 board47) from 0 to 292 step 4
theorem values47 : corners 47 board47 = true := by decide +kernel

end Grundy.Pack
