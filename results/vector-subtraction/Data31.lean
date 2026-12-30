import Data35
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board31 : Tree := candidate! 31
prove_batches verified31 using (testAll 31 board31) from 0 to 197 step 8
theorem values31 : corners 31 board31 = true := by decide +kernel

end Grundy.Pack
