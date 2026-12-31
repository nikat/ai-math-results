import MSSC.DocketSeries

/-! Count the complete directory, four words for every key occurrence,
two words for each accepted head, and one common tape per prefix. -/
namespace MSSC.RAM.Flow.PanelK.Design.Series
open Covering Covering.Bundle DonorK Kron LetterK MosaicK DocketK

variable {n m s r w i K J digit quota : Nat} {L : Spec s r} {p : Part n}
    {U : Design n m (m/K+1) w L} {S : U.Split p i}
    (Y : Series S quota)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit)
    (dest : Part n → Nat) (z base : Nat)

theorem all_num :
    ((Y.allTasks emptyPorts).map DocketK.num).sum = (Y.parts.map fun q => q.keys.length).sum := by
  have count := (Y.all_perm emptyPorts).length_eq
  simp only [List.length_flatMap,List.length_map] at count
  exact count

theorem all_heads :
    ((Y.allTasks emptyPorts).map fun P => P.C.parts.heads.length).sum =
      ((slice quota U.F).map fun B =>
        (((U.withJ B).groups p i).map fun g =>
          (OrbitK.heads U.F (p.stage i).D B g U.ok).length).sum).sum := by
  unfold allTasks
  induction slice quota U.F with
  | nil => rfl
  | cons B bs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,
      (Y.family B).tasks_heads,List.map_cons,List.sum_cons]
    rfl

private theorem streams_size (bs : List (Index n)) :
    let ss := bs.map fun B =>
      (Family.common (U.withJ B) Z,(Y.family B).tasks (emptyPorts B))
    let jobs := bs.flatMap fun B => (Y.family B).tasks (emptyPorts B)
    (streams Z dest i ss).length =
      4*(jobs.map DocketK.num).sum + 2*(jobs.map fun P => P.C.parts.heads.length).sum +
        bs.length * (Family.common U Z).length := by
  dsimp only [streams]
  induction bs with
  | nil => simp
  | cons B bs ih =>
    have eq : (Family.common (U.withJ B) Z).length = (Family.common U Z).length := by
      rw [Family.common_length,Family.common_length]
      rfl
    rw [List.map_cons,List.flatMap_cons,List.length_append,ih,List.flatMap_cons,
      List.map_append,List.map_append,List.sum_append,List.sum_append,List.length_cons,
      Nat.succ_mul bs.length]
    simp only [segment,payload,List.length_append,eq,
      (Y.family B).varying_size,(Y.family B).tasks_heads,(Y.family B).tasks_num]
    omega

theorem cells_length :
    (Y.cells Z dest z base).length =
      13*((Y.allTasks emptyPorts).length+1) +
      4*(Y.parts.map fun q => q.keys.length).sum +
      2*((Y.allTasks emptyPorts).map fun P => P.C.parts.heads.length).sum +
      Quota.ways (OrbitK.wt U.F) quota * (Family.common U Z).length := by
  have len : (streams Z dest i (Y.sections Z)).length =
      4*((Y.allTasks emptyPorts).map DocketK.num).sum +
      2*((Y.allTasks emptyPorts).map fun P => P.C.parts.heads.length).sum +
      (slice quota U.F).length * (Family.common U Z).length :=
    Y.streams_size Z dest (slice quota U.F)
  rw [cells,file_length,Y.merge,len,Y.all_num,slice_length]
  omega

theorem cells_length_prefixes :
    (Y.cells Z dest z base).length =
      13*((Y.allTasks emptyPorts).length+1) +
      4*(Y.parts.map fun q => q.keys.length).sum +
      2*((slice quota U.F).map fun B =>
        (((U.withJ B).groups p i).map fun g =>
          (OrbitK.heads U.F (p.stage i).D B g U.ok).length).sum).sum +
      Quota.ways (OrbitK.wt U.F) quota * (Family.common U Z).length := by
  rw [Y.cells_length,Y.all_heads]

end MSSC.RAM.Flow.PanelK.Design.Series
