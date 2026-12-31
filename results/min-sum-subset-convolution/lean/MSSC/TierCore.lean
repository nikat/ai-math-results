import MSSC.TierReplay
import MSSC.TierRun
import MSSC.TierBase
import MSSC.TallyCore
import MSSC.TallyBatch

/-! The accepted charge uses the product returned by the dense score
scans. The separate counter can be used while a candidate is pending. -/
namespace MSSC.Covering.Tier.Plan
open Mixed Quota Join ExactFilter RAM.Flow

variable {n : Nat} (s : Plan n) (F : Fin n → Bool)
  (opened : Label n → Bool) (maps : Nat → MapSpec n)

variable (β k : Nat) (f g h : Table n) {J : Nat}

theorem scan_charge (ok : InRange β k h) (whole : s.Whole F) {i : Nat} (hi : i < J) (d : Nat) :
    let u := 2 ^ bitWidth J (s.capacity F)
    let P := s.pool F opened maps β k f g h i
    let rs := s.scanFactors F opened maps β k f g h J
    let Q := (rs.take (i+1)).prod
    let t := s.stagePlan F maps i
    t.batchCost Q (AxisK.X β k f g h s.r) (AxisK.Y β k f g h s.r) (AxisK.Z β k f g h s.r) d ≤
      t.recordPrice d * t.records + 2^t.D.bits * 2^n * t.keyPrice d +
        9*((J+1)*P.cap / u^(i+1)) := by
  rw [s.scanFactors_eq]
  exact s.accepted_cost F opened maps β k f g h ok whole hi d

end MSSC.Covering.Tier.Plan
