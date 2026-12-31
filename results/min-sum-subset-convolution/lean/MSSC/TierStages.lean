import MSSC.TierCells
import MSSC.TierBatch
import MSSC.TierBuild
import MSSC.ExactCore

/-! One fixed cell partition works at every stage. Restrict each
linear map to the prefix and test the same first-operand quotas.
The linear maps may have different numbers of address bits. -/
namespace MSSC.Covering.Tier.Plan
open Mixed Quota Join ExactFilter RAM.Flow

variable {n : Nat} (s : Plan n) (F : Fin n → Bool)
  (opened : Label n → Bool) (maps : Nat → MapSpec n)

def restrict (F : Fin n → Bool) (D : MapSpec n) : MapSpec n where
  bits := D.bits
  D := fun a i => F i && D.D a i
  linear := by
    intro a b i
    simp only
    cases F i
    · rfl
    · exact D.linear a b i
  valid := D.valid

def stageMap (i : Nat) := withChecks (restrict F (maps i)) s.checks

def stagePlan (i : Nat) : Plan n :=
  { s with D := s.stageMap F maps i, valid := checkLayer_iff _ }

def probes := s.cells F opened (s.stageMap F maps)

theorem probes_perm : ((s.probes F opened maps).flatMap ProbeCell.cuts).Perm s.cuts :=
  s.cells_perm _ _ _

theorem probes_admissible (last : Nat) :
    ProbeCell.Admissible s.r (s.probes F opened maps) last := by
  intro c hc i _
  change c ∈ s.cells F opened (s.stageMap F maps) at hc
  rw [s.cells_masks hc]
  apply s.cells_fits (fun _ => checkLayer_iff _) _ hc
  intro j a v hv
  exact (Bool.and_eq_true _ _ |>.mp hv).1

theorem probes_batch (i Q : Nat) (X Y Z : Table n) (d : Nat) :
    let t := s.stagePlan F maps i
    t.batchCost Q X Y Z d ≤ t.recordPrice d * t.records + 2^t.D.bits * 2^n * t.keyPrice d +
      9*ExactFilter.count Q (Readout.moving s.r (event X Y Z) (s.probes F opened maps) i) := by
  apply (s.stagePlan F maps i).batch_moving Q X Y Z d (i:=i)
    (cells:=s.probes F opened maps) _ (s.probes_perm F opened maps)
  intro c hc
  exact congrFun (s.cells_masks hc) i

theorem probes_pick (E : ProbeCell.Encode n) (last D G B A m Q u : Nat) :
    let cs := s.probes F opened maps
    ((scan (Readout.scored s.r E cs last D G A (m*u) Q) (ExactFilter.limit (B*u))).getD (0,0)).1 =
      pick D B A m Q u (Readout.genuine s.r E cs G) (Readout.moving s.r E cs 0)
        (Readout.future s.r E cs last) :=
  Readout.scored_pick s.r E _ last (s.probes_admissible F opened maps last) D G B A m Q u

end MSSC.Covering.Tier.Plan
