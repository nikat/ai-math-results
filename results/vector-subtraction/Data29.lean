import Data33
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board29 : Tree := candidate! 29
prove_batches verified29 using (testAll 29 board29) from 0 to 184 step 8
theorem values29 : corners 29 board29 = true := by decide +kernel

end Grundy.Pack
