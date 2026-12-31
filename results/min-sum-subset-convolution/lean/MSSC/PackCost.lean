import MSSC.PackChoose

/-! The final polynomial lengths grow at most geometrically. Explicit
constants account for the initial copies and the three dot products. -/
namespace MSSC.Pack.Schedule
open Rates
variable (D : Schedule)

def potential (l : Nat) := D.total*l + D.d
def ratioNum := D.d+D.total
def constant := D.demand * D.ux * D.uy * D.uz * (D.ratioNum^2)^D.factors

theorem cost_pos_start : 0 < startCost D :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by have := D.pd; omega))

theorem size_pos (n : Nat) : 0 < D.size n :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) D.demand_pos)
    (Nat.mul_pos D.cost_pos.1 (Nat.mul_pos D.cost_pos.2.1
      (Nat.mul_pos D.cost_pos.2.2 (Nat.pow_pos (Nat.succ_pos _)))))

theorem potential_up (l : Nat) : D.potential (D.up l)*D.d ≤ D.potential l*D.ratioNum := by
  have e : D.delta l*D.d ≤ D.total*l+D.d := by
    rw [delta,Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  unfold potential ratioNum up
  calc
    _ = (D.total*l+D.d)*D.d+D.total*(D.delta l*D.d) := by grind
    _ ≤ (D.total*l+D.d)*D.d+D.total*(D.total*l+D.d) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left D.total e) _
    _ = _ := by grind

theorem potential_rise (n l : Nat) :
    D.potential (D.rise n l)*D.d^n ≤ D.potential l*D.ratioNum^n := by
  induction n generalizing l with
  | zero => simp [rise]
  | succ n ih =>
    have a := Nat.mul_le_mul_right D.d (ih (D.up l))
    have b := Nat.mul_le_mul_right (D.ratioNum^n) (D.potential_up l)
    rw [rise,Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc]
    refine Nat.le_trans a ?_
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using b

theorem width_rise (n : Nat) :
    D.lengthBound (D.rise n 1)*D.d^n ≤ D.ratioNum^2*D.ratioNum^n := by
  have le : D.lengthBound (D.rise n 1) ≤ D.potential (D.up (D.rise n 1)) := by
    unfold lengthBound potential
    have := D.pd
    omega
  have e : D.potential 1 = D.ratioNum := by simp [potential,ratioNum,Nat.add_comm]
  have p := D.potential_up (D.rise n 1)
  have h := Nat.le_trans (Nat.mul_le_mul_right D.d le) p
  have k := Nat.le_trans (Nat.le_mul_of_pos_right _ D.pd) h
  have g := Nat.mul_le_mul_right D.ratioNum (D.potential_rise n 1)
  rw [e] at g
  rw [Nat.pow_two]
  refine Nat.le_trans (Nat.mul_le_mul_right _ k) ?_
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using g

theorem geometric (n : Nat) :
    D.size n * (endCost D)^n ≤ D.constant * (startCost D)^n := by
  have h := Nat.pow_le_pow_left (D.width_rise n) D.factors
  have e := Nat.mul_le_mul_left (8^n*D.demand*D.ux*D.uy*D.uz) h
  simp only [size,constant,startCost,endCost,ratioNum,Nat.mul_pow,← Nat.pow_mul] at e ⊢
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using e

end MSSC.Pack.Schedule
