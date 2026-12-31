import MSSC.BundleCore
import MSSC.StageSeed

/-! Account for the assembly work of all splits. The address scan
already pays for a full traversal of the mask table, including the
case of a single address. -/
namespace MSSC.RAM.Flow.StageK
open Covering Covering.Bundle

variable {n : Nat} (p : Part n) (ps : List (Part n))

def cost (i : Nat) :=
  ShiftK.tableCost n (p.maps i).bits + 17 + (9 + (7 * (2*p.keys.length)+60))

theorem table_charge (i d : Nat) :
    4*ShiftK.tableCost n (p.maps i).bits + 119 ≤ ShiftK.scanCost (p.stage i) d := by
  have a : (p.maps i).bits < 2^(p.maps i).bits := Nat.lt_two_pow_self
  have lower : 61*n+134 ≤ 2^n*(ShapeK.keyPrice (p.stage i).B.length n+10)+26 := by
    have := Nat.le_mul_of_pos_left (ShapeK.keyPrice (p.stage i).B.length n+10)
      (Nat.two_pow_pos n)
    unfold ShapeK.keyPrice at *
    omega
  have scale := Nat.mul_le_mul_left (2^(p.maps i).bits) lower
  rw [Nat.mul_comm _ (61*n+134), Nat.add_mul (61*n),
    show 61*n = 4*(15*n)+n by omega, Nat.add_mul (4*(15*n)), Nat.mul_assoc 4] at scale
  rw [ShiftK.scanCost,show (p.stage i).D.bits = (p.maps i).bits from rfl,
    ShiftK.tableCost,Nat.mul_sub,Nat.mul_one,Nat.add_mul (15*n) 14]
  omega

theorem cost_le (i d : Nat) :
    cost p i + 7 ≤ ShiftK.scanCost (p.stage i) d + 14*p.keys.length := by
  have := table_charge p i d
  unfold cost
  omega

theorem sum_cost_le (i d : Nat) :
    (ps.map fun p => cost p i).sum + 7*ps.length ≤ scanCosts ps i d + 14*keyCount ps := by
  unfold scanCosts keyCount
  induction ps with
  | nil => simp
  | cons x xs ih =>
    have := cost_le x i d
    rw [List.map_cons,List.sum_cons,List.length_cons,List.map_cons,List.sum_cons,
      List.map_cons,List.sum_cons]
    omega

theorem allowance_le (i d t₀ B : Nat) :
    BundleK.allowance ps (fun p => cost p i) i d t₀ B ≤
      4*scanCosts ps i d + (95*n+40*t₀+140)*(keyCount ps+B+ps.length) + 9 := by
  have := sum_cost_le ps i d
  rw [BundleK.allowance,show 95*n+40*t₀+140 = 95*n+40*t₀+126+14 by omega,
    Nat.add_mul (95*n+40*t₀+126) 14]
  omega

theorem allowance_scaled (i d t₀ B : Nat) :
    4*BundleK.allowance ps (fun p => cost p i) i d t₀ B ≤
      13*scanCosts ps i d + 4*((95*n+40*t₀+126)*(keyCount ps+B+ps.length)) +
        56*keyCount ps + 253*ps.length + 36 := by
  have agg : 4*(ps.map fun p => cost p i).sum ≤
      scanCosts ps i d + 56*keyCount ps + 225*ps.length := by
    unfold scanCosts keyCount
    induction ps with
    | nil => simp
    | cons x xs ih =>
      have := table_charge x i d
      rw [List.map_cons,List.sum_cons,List.length_cons,List.map_cons,List.sum_cons,
        List.map_cons,List.sum_cons,cost]
      omega
  unfold BundleK.allowance
  omega

end MSSC.RAM.Flow.StageK
