import MSSC.CollectData

/-! The three signed arithmetic words and the two nonnegative
quantities needed to collect a dense answer fit the stage budget. -/
namespace MSSC.RAM.Flow.CollectK
open Covering Covering.Bundle

variable {n W q β k V : Nat} {f g h : Table n} {m : Mem}
    (p : Part n) (l : Join.Label n)

theorem target_width (prepared : AxisK.Prepared β k q f g h p.plan.r m) (hk : k ≤ β)
    (pos : 0 < V) (fits : V ≤ 2^q) (bits : AxisK.digits n β q+4 ≤ W) :
    Data W (AxisK.Z β k f g h p.plan.r l.1) ∧
      Data W (AxisK.Z β k f g h p.plan.r l.1 / ↑V) ∧
      Data W (AxisK.Z β k f g h p.plan.r l.1 / ↑V * ↑V) := by
  have hh := AxisK.minima_bound prepared.scaled hk
  rw [prepared.height] at hh
  have le := AxisK.shiftedZ_bound f g hk hh p.plan.r l.1
  unfold AxisK.digits at bits
  obtain ⟨div,mul⟩ := HistK.quotient_width pos le fits (W:=W) (by omega)
  exact ⟨Nat.le_trans (Kron.width_of_pow le) (by omega),div,by rw [Int.mul_comm]; exact mul⟩

variable (β k : Nat) (f g h : Table n) (i V : Nat) (l : Join.Label n)

theorem weight_width (bits : 2*n+2*(p.maps i).bits+7 ≤ W) :
    Data W (CellSumK.weight p.plan p.field p.maps i l : Int) := by
  have le := (CellSumK.weight_range p.plan p.field p.maps i l).2
  exact Nat.le_trans (Kron.width_of_pow (m:=(p.maps i).bits) (by simpa using le)) (by omega)

theorem dense_bound (whole : p.plan.Whole p.field) (hl : l ∈ p.keys) :
    DonorK.denseCount p β k f g h i V l ≤ 2^((p.maps i).bits+n) := by
  let cell := p.plan.cell p.field p.opened (p.plan.stageMap p.field p.maps) l
  have mem : cell ∈ (p.plan.probes p.field p.opened p.maps).filter ProbeCell.opened := by
    obtain ⟨key,op⟩ := List.mem_filter.mp hl
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem key,op⟩
  exact (CellSumK.rows_valid p.plan p.field p.opened p.maps β k f g h i V whole _
    (List.mem_map_of_mem mem)).2.2.1

theorem dense_width (whole : p.plan.Whole p.field) (hl : l ∈ p.keys)
    (bits : 2*n+2*(p.maps i).bits+7 ≤ W) :
    Data W (DonorK.denseCount p β k f g h i V l : Int) := by
  have le := dense_bound p β k f g h i V l whole hl
  exact Nat.le_trans (Kron.width_of_pow (m:=(p.maps i).bits+n) (by simpa using le)) (by omega)

end MSSC.RAM.Flow.CollectK
