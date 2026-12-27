import Bulk
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def board51 : Tree := candidate! 51
prove_batches verified51 using (checkRow 51 board51) from 0 to 316 step 4

end Grundy.Pack
