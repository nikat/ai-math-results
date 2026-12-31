import Data03
import Data05
import GapCheck
-- Wait for both table chains before starting the memory-intensive gap checks.
namespace Grundy.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 10000
prove_batches matched using (checkGap board41 board43) from 0 to 257 step 1
#print axioms matched
end Grundy.Pack
