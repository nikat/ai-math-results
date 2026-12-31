import Data09
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board5 : Tree := candidate! 5
prove_batches verified5 using (testAll 5 board5) from 0 to 41 step 8
theorem values5 : corners 5 board5 = true := by decide +kernel

end Grundy.Pack
