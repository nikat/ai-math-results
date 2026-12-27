import Data29
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board25 : Tree := candidate! 25
prove_batches verified25 using (testAll 25 board25) from 0 to 160 step 8
theorem values25 : corners 25 board25 = true := by decide +kernel

end Grundy.Pack
