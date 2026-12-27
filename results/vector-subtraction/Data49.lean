import Bulk
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board49 : Tree := candidate! 49
prove_batches verified49 using (testAll 49 board49) from 0 to 304 step 4
theorem values49 : corners 49 board49 = true := by decide +kernel

end Grundy.Pack
