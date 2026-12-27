import Data45
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board41 : Tree := candidate! 41
prove_batches verified41 using (testAll 41 board41) from 0 to 256 step 4
theorem values41 : corners 41 board41 = true := by decide +kernel

end Grundy.Pack
