import Data15
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board11 : Tree := candidate! 11
prove_batches verified11 using (testAll 11 board11) from 0 to 76 step 8
theorem values11 : corners 11 board11 = true := by decide +kernel

end Grundy.Pack
