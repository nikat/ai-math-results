import Data25
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board21 : Tree := candidate! 21
prove_batches verified21 using (testAll 21 board21) from 0 to 136 step 8
theorem values21 : corners 21 board21 = true := by decide +kernel

end Grundy.Pack
