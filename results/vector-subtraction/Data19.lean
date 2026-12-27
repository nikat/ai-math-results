import Data23
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board19 : Tree := candidate! 19
prove_batches verified19 using (testAll 19 board19) from 0 to 124 step 8
theorem values19 : corners 19 board19 = true := by decide +kernel

end Grundy.Pack
