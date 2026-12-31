import MSSC.DocketPanel
import MSSC.DocketTotals
import MSSC.DocketFile

/-! One contiguous, input-independent description drives all groups
of a panel. Placeholder addresses disappear before the program runs. -/
namespace MSSC.RAM.Flow.PanelK.Design.Series
open Covering Covering.Bundle DonorK Kron LetterK MosaicK DocketK

variable {n m s r w i K J digit quota : Nat} {L : Spec s r} {p : Part n}
    {U : Design n m (m/K+1) w L} {S : U.Split p i}
    (Y : Series S quota)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit)
    (dest : Part n → Nat) (z base : Nat)

def emptyPorts (_ : Index n) (_ : List (Index n)) : Ports := ⟨0,0,0,0,0,0,0⟩

def sections :=
  (slice quota U.F).map fun B =>
    (Family.common (U.withJ B) Z,(Y.family B).tasks (emptyPorts B))

def plan := arrange Z dest i z base (Y.sections Z)

def cells := file Z dest i z base (Y.sections Z)

theorem merge :
    (Y.sections Z).flatMap Prod.snd = Y.allTasks emptyPorts := by
  rw [sections,List.flatMap_map,allTasks]

theorem sections_common :
    ∀ s ∈ Y.sections Z, ∀ P ∈ s.2, DocketK.shared P Z = s.1 := by
  intro s hs
  obtain ⟨B,_,rfl⟩ := List.mem_map.mp hs
  exact (Y.family B).tasks_shared Z (emptyPorts B)

theorem plan_perm :
    ((Y.plan Z dest z base).flatMap fun A => A.parts.flatMap fun q =>
       (A.labels q).map (Prod.mk q)).Perm
        (Y.parts.flatMap fun q => q.keys.map (Prod.mk q)) := by
  rw [plan,arrange_flat _ _ _ _ _ _ _ (by intros; rfl),merge]
  exact Y.all_perm emptyPorts

theorem plan_length :
    (Y.plan Z dest z base).length = (Y.allTasks emptyPorts).length := by
  rw [plan,arrange_length,merge]

theorem plan_charge (j β E : Nat) :
    ((Y.plan Z dest z base).map fun P => P.charge Z j n β E).sum =
      ((Y.allTasks emptyPorts).map fun P => P.charge Z j n β E).sum := by
  rw [plan,arrange_charge,merge]

end MSSC.RAM.Flow.PanelK.Design.Series
