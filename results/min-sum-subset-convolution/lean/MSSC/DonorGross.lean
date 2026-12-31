import MSSC.BundlePart

/-! The dense stage supplies one measurement per open label. The
weighted sum is independent of the order used by the label tape. -/
namespace MSSC.RAM.Flow.DonorK
open Covering Covering.Bundle ExactFilter

variable {n : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i V : Nat)
  {ls : List (Join.Label n)}

def denseCount (l : Join.Label n) :=
  (p.stage i).D.readCount p.plan.r (p.plan.cellCuts p.field l)
    (Readout.query (p.plan.encoder β k f g h) V)

theorem gross_eq (keys : ls.Perm p.keys) :
    p.gross β k f g h i V =
      (ls.map fun l => CellSumK.weight p.plan p.field p.maps i l *
        denseCount p β k f g h i V l).sum := by
  rw [(keys.map _).sum_nat,Part.gross,CellSumK.gross,CellSumK.rows,Tier.Plan.probes,
    Tier.Plan.cells,List.filter_map,List.map_map,List.map_map]
  rfl

theorem gross_of_measure (keys : ls.Perm p.keys) (measure : Join.Label n → Nat)
    (ok : ∀ l ∈ p.keys, measure l = denseCount p β k f g h i V l) :
    p.gross β k f g h i V =
      (ls.map fun l => CellSumK.weight p.plan p.field p.maps i l * measure l).sum := by
  rw [gross_eq p β k f g h i V keys]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l hl
  rw [ok l (keys.mem_iff.mp hl)]

theorem gross_int (keys : ls.Perm p.keys) :
    (p.gross β k f g h i V : Int) =
      (ls.map fun l => (CellSumK.weight p.plan p.field p.maps i l : Int) *
        (denseCount p β k f g h i V l : Int)).sum := by
  rw [gross_eq p β k f g h i V keys]
  clear keys
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Int.natCast_add,
      Int.natCast_mul,ih]

theorem gross_of_measure_int (keys : ls.Perm p.keys) (measure : Join.Label n → Int)
    (ok : ∀ l ∈ p.keys, measure l = (denseCount p β k f g h i V l : Int)) :
    (p.gross β k f g h i V : Int) =
      (ls.map fun l => (CellSumK.weight p.plan p.field p.maps i l : Int) * measure l).sum := by
  rw [gross_int p β k f g h i V keys]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l hl
  rw [ok l (keys.mem_iff.mp hl)]

end MSSC.RAM.Flow.DonorK
