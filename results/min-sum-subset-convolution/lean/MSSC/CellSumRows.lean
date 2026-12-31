import MSSC.ScoreCore

/-! Each active cell contributes one quotient. Its denominator is local
to that cell and stage, so the division precedes the summation. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier Mixed ExactFilter

structure Row where
  dense : Nat
  reports : Nat
  kernel : Nat

def Row.value (x : Row) := (x.dense - x.reports) / x.kernel

variable {n : Nat}

def cellRow (r : Roles) (test : Test n) (i : Nat) (c : ProbeCell n) : Row :=
  ⟨(c.masks i).readCount r c.cuts test, (c.masks i).reports r c.cuts test,
    (c.masks i).kernel c.J⟩

theorem cellRow_value {r : Roles} {c : ProbeCell n} {i : Nat} (test : Test n)
    (fit : (c.masks i).Fits r c.cuts c.J) :
    (cellRow r test i c).value = trueCount r c.cuts test := by
  simp only [cellRow,Row.value]
  rw [(c.masks i).readCount_eq r c.cuts c.J fit test,Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ ((c.masks i).kernel_pos c.J)

private theorem dense_le (D : MapSpec n) (r : Roles) (xs : List (Cut n)) (test : Test n) :
    D.readCount r xs test ≤ 2^D.bits * xs.length := by
  induction xs with
  | nil => simp [MapSpec.readCount]
  | cons x xs ih =>
    rw [MapSpec.readCount,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,
      Nat.add_comm (2^D.bits * xs.length)]
    apply Nat.add_le_add _ ih
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (addresses_length _))

variable (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n) (β k : Nat) (f g h : Table n) (i V : Nat)

def rows := ((s.probes F opened maps).filter ProbeCell.opened).map
  (cellRow s.r (Readout.query (s.encoder β k f g h) V) i)

theorem rows_length : (rows s F opened maps β k f g h i V).length =
    (s.active F opened maps).length := by
  rw [rows,Tier.Plan.active,List.length_map,List.length_map]

theorem rows_sum : ((rows s F opened maps β k f g h i V).map Row.value).sum =
    count V (Joint.genuine (shiftedInputForm β f g k h s.r)
      (s.capacity F) (s.active F opened maps)) := by
  rw [← s.genuine_active F opened maps β k f g h,count,Readout.genuine,Tier.originals_open,
    ← List.countP_eq_length_filter,List.countP_map,List.countP_flatten,List.map_map,
    rows,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  have fit := s.probes_admissible F opened maps i c (List.mem_filter.mp hc).1 i (Nat.le_refl _)
  rw [Function.comp_apply,cellRow_value _ fit,Function.comp_apply,trueCount,
    List.countP_eq_length_filter]
  rfl

theorem rows_valid (whole : s.Whole F) :
    ∀ x ∈ rows s F opened maps β k f g h i V, 0 < x.kernel ∧
      x.dense = x.kernel * x.value + x.reports ∧ x.dense ≤ 2^((maps i).bits+n) ∧
      x.kernel ≤ 2^(maps i).bits := by
  intro x hx
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
  have inCells := (List.mem_filter.mp hc).1
  have fit := s.probes_admissible F opened maps i c inCells i (Nat.le_refl _)
  have same : (c.masks i).bits = (maps i).bits := by
    rw [s.cells_masks (F:=F) (opened:=opened) (maps:=s.stageMap F maps) inCells]
    rfl
  let test := Readout.query (s.encoder β k f g h) V
  refine ⟨(c.masks i).kernel_pos c.J, ?_, ?_, ?_⟩
  · rw [cellRow_value _ fit]
    exact (c.masks i).readCount_eq s.r c.cuts c.J fit test
  · rw [Nat.pow_add,← same]
    exact Nat.le_trans (dense_le _ _ _ _) (Nat.mul_le_mul_left _
      (Nat.le_trans (Nat.le_of_eq (s.probes_size F opened maps whole inCells)) (s.capacity_le F)))
  · rw [← same]
    change (c.masks i).kernel c.J ≤ _
    rw [MapSpec.kernel]
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (addresses_length _))

end MSSC.RAM.Flow.CellSumK
