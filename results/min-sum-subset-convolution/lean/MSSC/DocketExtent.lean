import MSSC.DocketSeries

/-! Each admissible prefix contributes at least one group. Its expanded
input tables fit the same workspace even when its final group is partial. -/
namespace MSSC.RAM.Flow.PanelK.Design.Series
open Covering Covering.Bundle DonorK LetterK MosaicK DocketK

variable {n m s r w i K J digit quota : Nat} {L : Spec s r} {p : Part n}
    {U : Design n m (m/K+1) w L} {S : U.Split p i}
    (Y : Series S quota)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit)

theorem section_nonempty : ∀ g ∈ Y.sections Z, g.2 ≠ [] := by
  intro g hg
  obtain ⟨B,_,rfl⟩ := List.mem_map.mp hg
  change (Y.family B).tasks (emptyPorts B) ≠ []
  intro h
  have len := (Y.family B).tasks_length (emptyPorts B)
  rw [h,List.length_nil] at len
  have empty := List.length_eq_zero_iff.mp len.symm
  change OrbitK.pools (L.R^m) (OrbitK.rows U.F (p.stage i).D B) = [] at empty
  have flat := OrbitK.pools_flatten (L.R^m) (OrbitK.rows U.F (p.stage i).D B)
  rw [empty,List.flatten_nil] at flat
  have size := congrArg List.length flat
  rw [List.length_nil,OrbitK.rows,OrbitK.reps_length] at size
  exact Nat.ne_of_lt (Nat.two_pow_pos _) size

theorem far {z H W : Nat}
    (last : Addr H W (z+3*((2^(p.stage i).D.bits*L.R^m)*
      (Quota.ways (coords U.loc).length U.A*(Quota.ways s L.x)^m))+
      3*(Quota.ways (coords U.loc).length U.B*(Quota.ways s L.y)^m))) :
    ∀ P ∈ Y.allTasks emptyPorts, Addr H W (height P z) := by
  intro P hP
  obtain ⟨B,_,hB⟩ := List.mem_flatMap.mp hP
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hB
  have size : g.val.length ≤ L.R^m := OrbitK.pool_size _ _ (Nat.pow_pos L.rows) _ g.property
  have head := Nat.le_trans (OrbitK.heads_length U.F (p.stage i).D B g.val U.ok)
    (Nat.mul_le_mul_left _ size)
  apply last.down
  change z+3*((OrbitK.heads U.F (p.stage i).D B g.val U.ok).length*
    (inner U.slot U.loc U.A L.x).length)+3*(rightList U.F B U.slot U.loc U.B L.y).length ≤ _
  rw [inner_length,rightList_length]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul_right _ head)) _) _

end MSSC.RAM.Flow.PanelK.Design.Series
