import MSSC.ChunkPolicy

/-! Each pass copies the positive records and consumes one batch of
reports. All passes together are linear in the labels and reports,
including the mandatory final pass on a possibly empty remainder. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK

variable {n Q : Nat}

theorem expected_bound (s : Plan n) (u : Mask.Addr s.D.bits) (β k q : Nat) (pos : 0 < Q)
    (f g h : Table n) (key : Nat) :
    (PayK.expected s u β k q pos f g h key).length ≤ 2^n := by
  rw [PayK.expected_length]
  exact s.hits_le_pow _ _ _ _ _ _

theorem emitted_bound (s : Plan n) (u : Mask.Addr s.D.bits) (β k q : Nat) (pos : 0 < Q)
    (f g h : Table n) (key : Nat) {ds : List OrderK.Report}
    (perm : ds.Perm (PayK.expected s u β k q pos f g h key)) :
    ds.length ≤ 2^n := by
  rw [perm.length_eq]
  exact expected_bound s u β k q pos f g h key

variable (n w L t : Nat)

/-- The first summand is the step count of StageK.copy on 3*L words. -/
def passCost (C : Nat) := 7*(3*L)+1 + settleTime n w L C

theorem passCost_eq (C : Nat) :
    passCost n w L C = (40*w+62)*L + (40*w+15*n+79)*C + 16*w+48 := by
  unfold passCost settleTime adjustTime matchTime OrderK.workSteps
  rw [Nat.mul_add w,←Nat.mul_assoc w,Nat.mul_comm w 40,Nat.mul_comm w 16,
    Nat.mul_add (40*w),Nat.add_mul (15*n) 22,Nat.add_mul (40*w) 62,
    Nat.add_mul (40*w+15*n) 79,Nat.add_mul (40*w) (15*n)]
  omega

def rate := 96*w+15*n+189

theorem full_charge {C : Nat} (full : max 1 L ≤ C) :
    passCost n w L C + t ≤ (rate n w+t)*C := by
  have a := Nat.mul_le_mul_left (40*w+62) (show L ≤ C by omega)
  have b := Nat.le_mul_of_pos_right (16*w+48+t) (show 0 < C by omega)
  rw [passCost_eq,
    show rate n w+t = (40*w+62)+(40*w+15*n+79)+(16*w+48+t) by unfold rate; omega,
    Nat.add_mul ((40*w+62)+(40*w+15*n+79)),Nat.add_mul (40*w+62) (40*w+15*n+79)]
  omega

theorem final_charge (C : Nat) :
    passCost n w L C + t ≤ (rate n w+t)*(L+C+1) := by
  have a := Nat.mul_le_mul_right L (show 40*w+62 ≤ rate n w+t by unfold rate; omega)
  have b := Nat.mul_le_mul_right C (show 40*w+15*n+79 ≤ rate n w+t by unfold rate; omega)
  have c : 16*w+48+t ≤ rate n w+t := by unfold rate; omega
  rw [passCost_eq,Nat.mul_succ (rate n w+t),Nat.mul_add (rate n w+t)]
  omega

variable (zs : List (List OrderK.Report))

theorem passes_eq :
    (zs.map fun z => passCost n w L z.length + t).sum =
      (40*w+62)*(zs.length*L) + (40*w+15*n+79)*zs.flatten.length +
        (16*w+48+t)*zs.length := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons,List.sum_cons,ih,passCost_eq,List.flatten_cons,List.length_append,
      List.length_cons,Nat.succ_mul zs.length L,Nat.mul_add (40*w+62),Nat.mul_add (40*w+15*n+79),
      Nat.mul_succ (16*w+48+t)]
    omega

theorem batches_charge :
    ((batches L zs).map fun z => passCost n w L z.length + t).sum ≤
      (rate n w+t)*(L+zs.flatten.length+1) := by
  obtain ⟨labels,passes⟩ := batches_count L zs
  have left := Nat.mul_le_mul_left (40*w+62)
    (show (batches L zs).length*L ≤ L+zs.flatten.length+1 by omega)
  have mid := Nat.mul_le_mul_left (40*w+15*n+79)
    (show zs.flatten.length ≤ L+zs.flatten.length+1 by omega)
  have right := Nat.mul_le_mul_left (16*w+48+t)
    (show (batches L zs).length ≤ L+zs.flatten.length+1 by omega)
  rw [passes_eq,batches_flatten,
    show rate n w+t = (40*w+62)+(40*w+15*n+79)+(16*w+48+t) by unfold rate; omega,
    Nat.add_mul ((40*w+62)+(40*w+15*n+79)),Nat.add_mul (40*w+62) (40*w+15*n+79)]
  exact Nat.add_le_add (Nat.add_le_add left mid) right

theorem batches_cost :
    ((batches L zs).map fun z => passCost n w L z.length).sum ≤
      (96*w+15*n+189)*(L+zs.flatten.length+1) := by
  simpa only [Nat.add_zero,rate] using batches_charge n w L 0 zs

end MSSC.RAM.Flow.ChunkK
