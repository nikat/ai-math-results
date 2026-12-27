import Data49
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board45 : Tree := candidate! 45
prove_batches verified45 using (testAll 45 board45) from 0 to 280 step 4
theorem values45 : corners 45 board45 = true := by decide +kernel

end Grundy.Pack
