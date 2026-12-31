import MSSC.TierCells
import MSSC.ExactCore

/-! Genuine events come from open cells in their original order.
On legal cuts the three shifted axis tables give exactly the three
entries used by the joint selector. -/
namespace MSSC.Covering.Tier
open Mixed RAM.Flow

variable {n : Nat} (β k : Nat) (f g h : Table n) (r : Roles)

theorem actual_shifted {x : Cut n} (hx : Legal x) :
    ProbeCell.actualEvent r
      (Join.event (AxisK.X β k f g h r) (AxisK.Y β k f g h r) (AxisK.Z β k f g h r)) x =
        Greedy.encode (shiftedInputForm β f g k h r) x := by
  change Valid x.1 x.2 at hx
  simp only [ProbeCell.actualEvent,Join.event,Greedy.encode,shiftedInputForm,axisForm,
    ite_eq_left hx,AxisK.X,AxisK.Y,AxisK.Z]

theorem originals_open (E : ProbeCell.Encode n) (cells : List (ProbeCell n)) :
    cells.flatMap (ProbeCell.originals r E) =
      ((cells.filter ProbeCell.opened).map ProbeCell.cuts).flatten.map
        (ProbeCell.actualEvent r E) := by
  induction cells with
  | nil => rfl
  | cons c cs ih =>
    cases op : c.opened <;>
      simp [ProbeCell.originals,op,ih]

theorem genuine_open (K : Nat) (cells : List (ProbeCell n))
    (legal : ∀ c ∈ cells, c.opened = true → ∀ x ∈ c.cuts, Legal x) :
    ExactFilter.Readout.genuine r
      (Join.event (AxisK.X β k f g h r) (AxisK.Y β k f g h r) (AxisK.Z β k f g h r))
      cells (K * (cells.filter ProbeCell.opened).length) =
    Joint.genuine (shiftedInputForm β f g k h r) K
      ((cells.filter ProbeCell.opened).map ProbeCell.cuts) := by
  rw [ExactFilter.Readout.genuine,Joint.genuine,List.length_map,originals_open]
  apply congrArg (Joint.Pool.mk _)
  apply List.map_congr_left
  intro x hx
  obtain ⟨xs,hxs,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hxs
  obtain ⟨hc,op⟩ := List.mem_filter.mp hc
  exact actual_shifted β k f g h r (legal c hc op x hx)

theorem genuine_eq (K : Nat) (cells : List (ProbeCell n))
    (legal : ∀ c ∈ cells, ∀ x ∈ c.cuts, Legal x) :
    ExactFilter.Readout.genuine r
      (Join.event (AxisK.X β k f g h r) (AxisK.Y β k f g h r) (AxisK.Z β k f g h r))
      cells (K * (cells.filter ProbeCell.opened).length) =
    Joint.genuine (shiftedInputForm β f g k h r) K
      ((cells.filter ProbeCell.opened).map ProbeCell.cuts) :=
  genuine_open β k f g h r K cells (fun c hc _ => legal c hc)

theorem Plan.cells_legal (s : Plan n) {F : Fin n → Bool} {opened : Join.Label n → Bool}
    {maps : Nat → MapSpec n} {c : ProbeCell n} (hc : c ∈ s.cells F opened maps)
    {x : Cut n} (hx : x ∈ c.cuts) : Legal x :=
  splitCuts_legal (s.cells_access hc hx).1

theorem Plan.genuine_cells (s : Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n) (K : Nat) :
    ExactFilter.Readout.genuine s.r
      (Join.event (AxisK.X β k f g h s.r) (AxisK.Y β k f g h s.r) (AxisK.Z β k f g h s.r))
      (s.cells F opened maps) (K * ((s.cells F opened maps).filter ProbeCell.opened).length) =
    Joint.genuine (shiftedInputForm β f g k h s.r) K
      (((s.cells F opened maps).filter ProbeCell.opened).map ProbeCell.cuts) :=
  genuine_eq β k f g h s.r K _ (fun _ hc _ hx => s.cells_legal hc hx)

end MSSC.Covering.Tier
