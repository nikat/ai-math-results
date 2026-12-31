import MSSC.PanelFamily

/-! Each group uses its actual number of accepted heads. The second
input is charged once per group, including a final partial group. -/
namespace MSSC.RAM.Flow.PanelK.Design
open Covering Covering.Bundle DonorK LetterK

variable {n m s r d w : Nat} {L : Spec s r} (U : Design n m d w L) (p : Part n) (i : Nat)

def entries (g : List (Index n)) :=
  (OrbitK.heads U.F (p.stage i).D U.J g U.ok).length * (inner U.slot U.loc U.A L.x).length +
    (rightList U.F U.J U.slot U.loc U.B L.y).length

abbrev N := ((U.groups p i).map (U.entries p i)).sum

theorem headers_bound :
    ((U.groups p i).map fun g => (OrbitK.heads U.F (p.stage i).D U.J g U.ok).length).sum ≤
      2^OrbitK.wt (OrbitK.active U.F U.J) *
        (p.stage i).D.kernel (mask fun j => !OrbitK.active U.F U.J j) := by
  rw [←OrbitK.rows_count,Nat.mul_comm _ (2^(p.stage i).D.bits)]
  exact OrbitK.gathered _ U.F _ U.J _ U.ok

theorem entries_split :
    ((U.groups p i).map (U.entries p i)).sum =
      ((U.groups p i).map fun g => (OrbitK.heads U.F (p.stage i).D U.J g U.ok).length *
        (inner U.slot U.loc U.A L.x).length).sum +
      (U.groups p i).length * (rightList U.F U.J U.slot U.loc U.B L.y).length := by
  induction U.groups p i with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,
      Nat.succ_mul,entries,ih]
    ac_rfl

theorem entries_bound :
    ((U.groups p i).map (U.entries p i)).sum ≤
      2^OrbitK.wt (OrbitK.active U.F U.J) *
        (p.stage i).D.kernel (mask fun j => !OrbitK.active U.F U.J j) *
        (Quota.ways (coords U.loc).length U.A * (Quota.ways s L.x)^m) +
      (U.groups p i).length * (Quota.ways (coords U.loc).length U.B * (Quota.ways s L.y)^m) := by
  rw [entries_split,rightList_length,←inner_length U.slot U.loc U.A L.x,
    ←OrbitK.rows_count,Nat.mul_comm _ (2^(p.stage i).D.bits)]
  exact Nat.add_le_add_right (OrbitK.gathered_fixed _ U.F _ U.J _ U.ok _) _

end MSSC.RAM.Flow.PanelK.Design
