import HeapBounds.OpenMeans
import HeapBounds.OpenMatched
import HeapBounds.OpenWinner
import HeapBounds.OpenLoser

namespace HeapBounds.Truncation.Concrete.Count.Adaptive.Open
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Closed prices for all prefixes of high calls followed by a final low. -/

theorem win00 : win 0 0 = 819363528223/158313066630 := by
  apply mul_right_cancel₀ total_pos.ne'
  rw [win_mass,total_eq,mass,L00,R_0,X00,Y_0]
  norm_num

theorem win10 : win 1 0 = 1610928861373/158313066630 := by
  apply mul_right_cancel₀ total_pos.ne'
  rw [win_mass,total_eq,mass,L10,R_0,X10,Y_0]
  norm_num

theorem lose0 : lose 0 = 2087271612675703/860827299800625 := by
  apply mul_right_cancel₀ total_pos.ne'
  rw [lose_mass,total_eq,mass,L_0,R00,X_0,Y00]
  norm_num

theorem lose1 : lose 1 = 6396343098553828/860827299800625 := by
  apply mul_right_cancel₀ total_pos.ne'
  rw [lose_mass,total_eq,mass,L_0,R10,X_0,Y10]
  norm_num

theorem win_last (m : ℕ) : win m 0 = 819363528223/158313066630 + 5*m := by
  cases m with
  | zero => rw [win00]; norm_num
  | succ m => rw [win_front,win10,A1,A2]; push_cast; ring

theorem lose_all (m : ℕ) : lose m = 2087271612675703/860827299800625 + m*(B 2-B 1) := by
  cases m with
  | zero => rw [lose0]; norm_num
  | succ m => rw [lose_front,lose1,B1,B2]; push_cast; ring

theorem aOne (m : ℕ) : A (1+m) = A 1 + m*(A 2-A 1) := by
  rw [Nat.add_comm 1 m,riseA]

theorem bOne (m : ℕ) : B (1+m) = B 1 + m*(B 2-B 1) := by
  rw [Nat.add_comm 1 m,riseB]

theorem end_control (m : ℕ) :
    plainCost (thirtyOne.initial first5 false) (line m 0) =
    (72258039432378217+72309493183252500*m)/12051582197208750 := by
  rw [control_run,riseA' 0 m,win_last,B0,A1,A2]
  simp only [gap,ite_true,Nat.zero_add,Nat.cast_zero]
  ring

theorem end_guard (m : ℕ) :
    plainCost (thirtyOne.initial first5 true) (line m 0) =
    (5178211138783869043+7179929874893435625*m)/1102719771044600625 := by
  rw [guard_run,riseA' 0 m,riseB' 0 m,win_last,lose_all,B0,A0,A1,A2,B1,B2]
  simp only [Nat.zero_add,Nat.cast_zero]
  ring

theorem low : plainCost (thirtyOne.initial first5 true) [.L] = 5178211138783869043/1102719771044600625 ∧
    plainCost (thirtyOne.initial first5 false) [.L] = 2491656532150973/415571799903750 := by
  change plainCost _ (line 0 0) = _ ∧ plainCost _ (line 0 0) = _
  rw [end_guard,end_control]
  norm_num

#print axioms HeapBounds.Truncation.Concrete.Count.Adaptive.Open.low

end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
