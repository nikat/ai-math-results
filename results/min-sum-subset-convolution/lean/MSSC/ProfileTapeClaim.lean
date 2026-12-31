import MSSC.ProfileTapeMiddle
import MSSC.PackDispatchOneWorker
import MSSC.PackSingle

/-! Deterministic time and peak space for the full convolution on
signed inputs. One program and one polynomial per design work for
all dimensions and bit widths. -/

namespace MSSC.Edition2

/-- Table 1, with exact rational bases and no assumptions about
the existence of a fast kernel or a counting program. -/
theorem signed_bounds : Claim := by
  apply Profile.Fixed.claim_of_workers
  intro D F
  exact Profile.Fixed.Single.worker (F:=F) (k:=128 * rateUnit)
    (F.single (by decide)) (by decide) (by decide)

/-- The fastest design in the table. -/
theorem first_bound : Bound first := signed_bounds first (by simp [designs])

/-- The smallest space base in the table. -/
theorem seventh_bound : Bound seventh := signed_bounds seventh (by simp [designs])

end MSSC.Edition2

#print axioms MSSC.Edition2.signed_bounds
#print axioms MSSC.Edition2.first_bound
#print axioms MSSC.Edition2.seventh_bound
