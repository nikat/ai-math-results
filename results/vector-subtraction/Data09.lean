import Data13
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board9 : Tree := candidate! 9
prove_batches verified9 using (testAll 9 board9) from 0 to 64 step 8
theorem values9 : corners 9 board9 = true := by decide +kernel

end Grundy.Pack
