import MSSC.PackIncrementCollect
import MSSC.PackRefundPrice

/-! Only nonzero addresses need a correction. The sweep preserves
all multiplicities, including those of stationary nonzero addresses. -/
namespace MSSC.Edition2.Dense.Pattern
open Block Contraction

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p)

def sweep (f : Rectangle.FunctionOn v) :=
  total v.cellCount fun c => total (2^v.t) fun a => total v.cutCount fun u =>
    if v.active c a ∧ a.val ≠ 0 then f c a u else 0

def scanCost (w : Binary.Zone) (j : Nat) :=
  4^(j+1)*(v.keys+v.leftPrice w+v.rightPrice w+1)

def scanSpace := 2*2^(v.z.n+m*v.b)+1

end MSSC.Edition2.Dense.Pattern
