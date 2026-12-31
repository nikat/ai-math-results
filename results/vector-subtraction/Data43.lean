import Bulk
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board43 : Tree := candidate! 43
prove_batches verified43 using (checkRow 43 board43) from 0 to 269 step 4

end Grundy.Pack
