import HeapBounds.OpenEnd
import HeapBounds.OpenTail
import HeapBounds.OpenLong

namespace HeapBounds.Truncation.Concrete.Count.Adaptive.Open
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Closed prices for every adaptive input with a single low call and a nonempty high suffix. -/

theorem win01 : win 0 1 = 3950447743109/316626133260 := by
  apply mul_right_cancel₀ total_pos.ne'
  rw [win_mass,total_eq,mass,L01,R_0,X01,Y_0]
  norm_num

theorem win02 : win 0 2 = 5533578409409/316626133260 := by
  apply mul_right_cancel₀ total_pos.ne'
  rw [win_mass,total_eq,mass,L02,R_0,X02,Y_0]
  norm_num

theorem win11 : win 1 1 = 5533578409409/316626133260 := by
  apply mul_right_cancel₀ total_pos.ne'
  rw [win_mass,total_eq,mass,L11,R_0,X11,Y_0]
  norm_num

theorem win12 : win 1 2 = 7116709075709/316626133260 := by
  apply mul_right_cancel₀ total_pos.ne'
  rw [win_mass,total_eq,mass,L12,R_0,X12,Y_0]
  norm_num

theorem win_first (m : ℕ) : win m 1 = 3950447743109/316626133260 + 5*m := by
  cases m with
  | zero => rw [win01]; norm_num
  | succ m => rw [win_front,win11,A1,A2]; push_cast; ring

theorem win_second (m : ℕ) : win m 2 = 5533578409409/316626133260 + 5*m := by
  cases m with
  | zero => rw [win02]; norm_num
  | succ m => rw [win_front,win12,A1,A2]; push_cast; ring

theorem win_full (m k : ℕ) : win m (k+1) = 3950447743109/316626133260 + 5*m + 5*k := by
  rw [win_tail,win_first,win_second]
  ring

theorem long_control (m k : ℕ) :
    plainCost (thirtyOne.initial first5 false) (line m (k+1)) =
    (169667510552657592+72309493183252500*m+72343489759502500*k)/12051582197208750 := by
  rw [control_run,riseA' (k+1) m,aOne m,win_full,win_last,riseB k,B0,A1,A2,B1,B2]
  simp only [gap,Nat.succ_ne_zero,ite_false]
  push_cast
  ring

theorem long_guard (m k : ℕ) :
    plainCost (thirtyOne.initial first5 true) (line m (k+1)) =
    (13970929608097036543+7179929874893435625*m+6634211046858900000*k)/1102719771044600625 := by
  rw [guard_run,riseA' (k+1) m,riseB' (k+1) m,bOne m,win_full,lose_all,riseA k,B0,A0,A1,A2,B1,B2]
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
