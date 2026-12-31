import MSSC.DocketMove

/-! The varying tapes contain two words per accepted head and four
per request. Routing preserves the number of requests, even with
repeated labels or a partially filled last group. -/
namespace MSSC.RAM.Flow.PanelK.Design.Family
open Covering Covering.Bundle MosaicK LetterK DocketK

variable {n m s r w i K J digit : Nat} {L : Spec s r} {p : Part n}
    {U : Design n m (m/K+1) w L} {S : U.Split p i}
    (Y : Family S) (ptr : List (Index n) → Ports)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit)
    (dest : Part n → Nat)

theorem tasks_num :
    ((Y.tasks ptr).map DocketK.num).sum = (Y.parts.map fun q => (Y.xs q).length).sum := by
  have jobs := (Y.tasks_perm ptr).length_eq
  simp only [List.length_flatMap,List.length_map] at jobs
  exact jobs

theorem tasks_heads :
    ((Y.tasks ptr).map fun P => P.C.parts.heads.length).sum =
      ((U.groups p i).map fun g => (OrbitK.heads U.F (p.stage i).D U.J g U.ok).length).sum := by
  rw [tasks,List.map_map]
  let size := fun g => (OrbitK.heads U.F (p.stage i).D U.J g U.ok).length
  change ((U.groups p i).attach.map fun g => size g.val).sum = _
  rw [List.attach_map_val (f:=size)]

theorem varying_size :
    ((Y.tasks ptr).flatMap fun P => varying P Z dest i).length =
      2*((U.groups p i).map fun g => (OrbitK.heads U.F (p.stage i).D U.J g U.ok).length).sum +
      4*(Y.parts.map fun q => (Y.xs q).length).sum := by
  rw [←Y.tasks_num ptr,←Y.tasks_heads ptr]
  induction Y.tasks ptr with
  | nil => simp
  | cons P ps ih =>
    rw [List.flatMap_cons,List.length_append,varying_length,ih,List.map_cons,List.map_cons,
      List.sum_cons,List.sum_cons,Nat.mul_add,Nat.mul_add]
    omega

theorem varying_bound :
    ((Y.tasks ptr).flatMap fun P => varying P Z dest i).length ≤
      2*(2^OrbitK.wt (OrbitK.active U.F U.J) *
        (p.stage i).D.kernel (mask fun j => !OrbitK.active U.F U.J j)) +
      4*(Y.parts.map fun q => (Y.xs q).length).sum := by
  rw [Y.varying_size]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (U.headers_bound p i)) _

end MSSC.RAM.Flow.PanelK.Design.Family
