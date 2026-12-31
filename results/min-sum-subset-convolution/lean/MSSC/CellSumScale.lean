import MSSC.CellSumAggregate

/-! The weighted dense mass and the total correction fit in a
single word of linear width. No input weight can be zero. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier Mixed ExactFilter

variable {n β k J t i V H W T d b : Nat} {f g h : Table n} {v m : Mem}
    {R : Nat → Prop} {c : Cmd}
    (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n)

variable (β k : Nat) (f g h : Table n) (i : Nat) (pos : 0 < V) (d : Nat)

theorem weight_range (l : Join.Label n) : 0 < weight s F maps i l ∧
    weight s F maps i l ≤ 2^(maps i).bits := by
  refine ⟨?_,Nat.div_le_self ..⟩
  have ok : weight s F maps i l * (s.stageMap F maps i).kernel l.2 = 2^(maps i).bits :=
    quotient_mul (s.stageMap F maps i) l.2
  exact Nat.pos_of_mul_pos_right (by rw [ok]; exact Nat.two_pow_pos _)

def gross (V : Nat) :=
  ((rows s F opened maps β k f g h i V).map (scaled (2^(maps i).bits))).sum

def deduction :=
  ((stageTags s F maps i pos d β k f g h).map (costTag F opened (weight s F maps i))).sum

theorem deduction_le :
    deduction s F opened maps β k f g h i pos d ≤ 2^((maps i).bits+((maps i).bits+2*n)) := by
  have small (zs : List OrderK.Report) :
      (zs.map (costTag F opened (weight s F maps i))).sum ≤ 2^(maps i).bits * zs.length := by
    induction zs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
      refine Nat.add_le_add ih ?_
      simp only [costTag]
      split
      · exact (weight_range _ _ _ _ _).2
      · exact Nat.zero_le _
  unfold deduction
  apply Nat.le_trans (small _)
  rw [stageTags_length,Nat.pow_add]
  exact Nat.mul_le_mul_left _ (by
    rw [ShiftK.answer,← ShiftK.sum_eq]
    exact ShiftK.total_bound _)

theorem gross_eq (whole : s.Whole F) :
    gross s F opened maps β k f g h i V =
      2^(maps i).bits * count V (original s F opened maps β k f g h) +
        deduction s F opened maps β k f g h i pos d :=
  aggregate s F opened maps β k f g h i pos d whole

theorem gross_le (whole : s.Whole F) (positive : 0 < V) :
    gross s F opened maps β k f g h i V ≤ 2^(2*(maps i).bits+2*n+1) := by
  have r := deduction_le s F opened maps β k f g h i positive 0
  have c := Nat.mul_le_mul_left (2^(maps i).bits) (value_bound s F opened maps
    (β:=β) (k:=k) (f:=f) (g:=g) (h:=h) (V:=V) whole)
  have top := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (maps i).bits+2*n ≤ 2*(maps i).bits+2*n by omega)
  rw [← Nat.pow_add] at c
  rw [show (maps i).bits+((maps i).bits+2*n) = 2*(maps i).bits+2*n by omega] at r
  rw [gross_eq s F opened maps β k f g h i positive 0 whole,Nat.pow_succ]
  omega

end MSSC.RAM.Flow.CellSumK
