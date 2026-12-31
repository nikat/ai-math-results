import MSSC.MountStage

/-! Use a common directory address for all stages. Each variable
stream ends at the directory, whose size depends only on the number
of batches. Moving either tape leaves its length unchanged. -/
namespace MSSC.RAM.Flow.PanelK.Design.Series
open Covering Covering.Bundle LetterK MosaicK DocketK

variable {n m s r w i K J digit quota : Nat} {L : Spec s r} {p : Part n}
    {U : Design n m (m/K+1) w L} {S : U.Split p i}
    (Y : Series S quota)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit)
    (dest : Part n → Nat) (z base : Nat) {floor dir b : Nat}

def streamSize :=
  4*(Y.parts.map fun q => q.keys.length).sum +
  2*((Y.allTasks emptyPorts).map fun P => P.C.parts.heads.length).sum +
  Quota.ways (OrbitK.wt U.F) quota * (Family.common U Z).length

theorem streams_length :
    (streams Z dest i (Y.sections Z)).length = Y.streamSize Z := by
  have len := Y.cells_length Z dest 0 0
  rw [cells,file_length,Y.merge] at len
  unfold streamSize
  omega

theorem streams_length_eq (dest' : Part n → Nat) :
    (streams Z dest i (Y.sections Z)).length = (streams Z dest' i (Y.sections Z)).length := by
  rw [Y.streams_length,Y.streams_length]

theorem cells_size :
    (Y.cells Z dest z base).length =
      Y.streamSize Z + 13*(1+(Y.allTasks emptyPorts).length) := by
  rw [cells,file_length,Y.merge,Y.streams_length,Nat.add_comm 1]

theorem cells_length_eq (dest' : Part n → Nat) (z' base' : Nat) :
    (Y.cells Z dest z base).length = (Y.cells Z dest' z' base').length := by
  rw [Y.cells_size,Y.cells_size]

theorem jobs_le_cells :
    (Y.allTasks emptyPorts).length ≤ (Y.cells Z dest z base).length := by
  rw [Y.cells_size]
  omega

theorem location_sub (h : (streams Z dest i (Y.sections Z)).length ≤ dir) :
    Y.location Z dest (dir-(streams Z dest i (Y.sections Z)).length) = dir :=
  Nat.sub_add_cancel h

def imageBase (dir : Nat) := dir-Y.streamSize Z

theorem image_location (h : Y.streamSize Z ≤ dir) :
    Y.location Z dest (Y.imageBase Z dir) = dir := by
  rw [location,DocketK.dir,imageBase,Y.streams_length,Nat.sub_add_cancel h]

theorem image_fit (lo : floor+Y.streamSize Z ≤ dir)
    (hi : dir+13*(1+(Y.allTasks emptyPorts).length) ≤ b) :
    floor ≤ Y.imageBase Z dir ∧
      Y.imageBase Z dir + (Y.cells Z dest z (Y.imageBase Z dir)).length ≤ b := by
  rw [Y.cells_size,imageBase]
  omega

theorem offset_fit (lo : floor+(streams Z dest i (Y.sections Z)).length ≤ dir)
    (hi : dir+13*(1+(Y.allTasks emptyPorts).length) ≤ b) :
    let a := dir-(streams Z dest i (Y.sections Z)).length
    floor ≤ a ∧ a + (Y.cells Z dest z a).length ≤ b := by
  rw [Y.streams_length] at lo ⊢
  exact Y.image_fit Z dest z lo hi

end MSSC.RAM.Flow.PanelK.Design.Series
