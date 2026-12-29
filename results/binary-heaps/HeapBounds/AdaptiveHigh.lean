import HeapBounds.AdaptiveStats

namespace HeapBounds.Truncation.Concrete.Count.Adaptive
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

open High

theorem total_eq : total = 5277102221/2316250250 := by
  rw [total,mass,L_0,R_0,X_0,Y_0]
  norm_num

theorem total_pos : 0 < total := by rw [total_eq]; norm_num

theorem A0 : A 0 = 4200035031/5277102221 := by
  apply mul_right_cancel₀ total_pos.ne'
  rw [A_mass _ total_pos,total_eq,mass,L_1,R_0,X_1,Y_0]
  norm_num

theorem A1 : A 1 = 79653051667/10554204442 := by
  apply mul_right_cancel₀ total_pos.ne'
  rw [A_mass _ total_pos,total_eq,mass,L_2,R_0,X_2,Y_0]
  norm_num

theorem A2 : A 2 = 132424073877/10554204442 := by
  apply mul_right_cancel₀ total_pos.ne'
  rw [A_mass _ total_pos,total_eq,mass,L_3,R_0,X_3,Y_0]
  norm_num

theorem B0 : B 0 = 2280173507473/3298188888125 := by
  apply mul_right_cancel₀ total_pos.ne'
  rw [B_mass _ total_pos,total_eq,mass,L_0,R_1,X_0,Y_1]
  norm_num

theorem B1 : B 1 = 544910752369842/95647477755625 := by
  apply mul_right_cancel₀ total_pos.ne'
  rw [B_mass _ total_pos,total_eq,mass,L_0,R_2,X_0,Y_2]
  norm_num

theorem B2 : B 2 = 1023696473022967/95647477755625 := by
  apply mul_right_cancel₀ total_pos.ne'
  rw [B_mass _ total_pos,total_eq,mass,L_0,R_3,X_0,Y_3]
  norm_num

theorem high_control (n : ℕ) : plainCost (thirtyOne.initial first5 false) (word (n+1)) =
    (60939882083071+39578266657500*n)/6596377776250 := by
  rw [control,riseA,A1,A2,B0]
  push_cast
  ring

theorem high_adaptive (n : ℕ) : plainCost (thirtyOne.initial first5 true) (word (n+1)) =
    (51691120333492862+37989046957108125*n)/5834496143093125 := by
  rw [adaptive,riseA,riseB,A1,A2,B0,B1,B2,A0]
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Count.Adaptive
