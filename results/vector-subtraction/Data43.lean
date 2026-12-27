import Data47
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board43 : Tree := candidate! 43
prove_batches verified43 using (testAll 43 board43) from 0 to 268 step 4
theorem values43 : corners 43 board43 = true := by decide +kernel

end Grundy.Pack
