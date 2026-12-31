import MSSC.ReplayTime
import MSSC.ReplayWidth

/-! Updated families have the same static split masks. One initial
estimate bounds every later selection, independently of which cells
close in each round. -/
namespace MSSC.RAM.Flow.ReplayK
open ArchiveK SpliceK Covering Covering.Bundle Mixed LetterK MosaicK
open RingK FoldK FuseK ScoreK BundleK

variable {n s r w K N digit β k cap J H W T d a b : Nat}
    {L : Spec s r} {ρ : Roles} {f g h : Table n} {v m : Mem} {R : Cut n → Int}

structure Task (n K w J : Nat) (L : Spec s r) (ρ : Roles) (cap : Nat) where
  ps : List (Part n)
  sheets : (i : Nat) → i < J → Sheet n i K w L
  uniform : Uniform ps ρ cap
  ne : ps ≠ []
  nd : (ps.map fieldTag).Nodup
  parts : ∀ i, ∀ hi : i < J, (sheets i hi).family.parts = ps
  small : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ n

namespace Task
variable (P : Task n K w J L ρ cap) (t : MSSC.Cells.Trial R)

theorem masks (i : Nat) (hi : i < J) : ((P.sheets i hi).family.parts.map fieldTag).Nodup := by
  rw [P.parts i hi]
  exact P.nd

def update : Task n K w J L ρ cap where
  ps := P.ps.map (updatedPart t)
  sheets := updateSheets P.sheets t P.masks
  uniform := P.uniform.updated t
  ne := fun eq => P.ne (List.map_eq_nil_iff.mp eq)
  nd := by rw [List.map_map]; exact P.nd
  parts := by
    intro i hi
    rw [updateSheets,parts_updated,P.parts]
  small := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact P.small q hq

variable
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)

structure Fits (β T H W : Nat) : Prop where
  time : steps Z P.sheets P.ps β cap ≤ T
  high : peak Z P.sheets P.ps β cap + 1 ≤ H
  bits : SpliceK.width Z P.sheets P.ps β cap ≤ W

theorem Fits.update {P : Task n K w J L ρ cap}
    (fit : P.Fits Z β T H W) : (P.update t).Fits Z β T H W :=
  ⟨Nat.le_trans (steps_updated Z P.sheets P.ps t P.masks β cap) fit.time,
    Nat.le_trans (Nat.add_le_add_right (peak_updated Z P.sheets P.ps t P.masks β cap) 1)
      fit.high,
    Nat.le_trans (width_updated Z P.sheets P.ps t P.masks β cap) fit.bits⟩

def after (ts : List (MSSC.Cells.Trial R)) :=
  ts.foldl (fun q u => q.update u) P

theorem after_ps (ts : List (MSSC.Cells.Trial R)) :
    (P.after ts).ps = Bundle.remaining P.ps ts := by
  induction ts generalizing P with
  | nil => rfl
  | cons t ts ih => exact ih (P.update t)

theorem after_fits (fit : P.Fits Z β T H W) (ts : List (MSSC.Cells.Trial R)) :
    (P.after ts).Fits Z β T H W := by
  induction ts generalizing P with
  | nil => exact fit
  | cons t ts ih => exact ih _ (Fits.update t Z fit)

end Task

end MSSC.RAM.Flow.ReplayK
