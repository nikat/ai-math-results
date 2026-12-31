import MSSC.MountStage

/-! Construct the post-installation state and both protected regions
from one assignment of the split addresses per stage. -/
namespace MSSC.RAM.Flow.MountK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK
open CollectK PanelK.Design

variable {n s r w K J digit β k cap rounds H W T t₀ : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles}
    {f g h : Table n} {R : Nat → Prop} {view : Mem}
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit)

def prepared (ps : List (Part n)) (β k : Nat) (f g h : Table n) (ρ : Roles)
    (cap rounds H W T t₀ : Nat) (R : Nat → Prop) (view : Mem) :=
  let q := ScoreK.trialBits n β rounds
  let j := 24*rounds+1
  ∀ i, i < rounds →
    let E := min cap.log2 (bitWidth rounds cap*(i+1))
    let B := PayK.reportReserve rounds cap i (pool β k f g h ps i).cap
    ∃ (m quota : Nat) (Y : Design n m (m/K+1) w L) (p : Part n) (S : Y.Split p i) (F : Series S quota),
    ∃ (A : Plan n) (d x a b z base e : Nat),
      let jobs := F.allTasks Series.emptyPorts
      let xs := F.cells Z A.target z base
      A.Stage F Z ps β k q (rounds-1-i) rounds B H W d x a b z base j E e f g h ρ R view ∧
      (jobs.map fun P => P.charge Z j n β E).sum + 23*(active ps).length +
        8*jobs.length + 8*Plan.size ps xs + 26 + StageK.budget ps i (AxisK.digits n β q) t₀ B ≤ T

theorem docket
    (data : prepared Z ps β k f g h ρ cap rounds H W T t₀ R view) :
    DocketK.prepared Z ps β k f g h ρ cap rounds H W T t₀ R view := by
  intro i hi
  obtain ⟨m,quota,Y,p,S,F,A,d,x,a,b,z,base,e,stage,cost⟩ := data i hi
  refine ⟨m,quota,Y,p,S,F,d,x,a,b,_,_,_,_,A.root,A.pt,A.work,A.keys,z,base,e,
    stage.eq,stage.layout,stage.sources.prepared stage.stored stage.inputs stage.axes,
    fun l hl => stage.sources.preserve stage.stored l (stage.axes l hl),stage.ready,?_⟩
  rw [stage.sources.state_length]
  exact cost

end MSSC.RAM.Flow.MountK
