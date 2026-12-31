import MSSC.PackBernoulli

/-! One scale, chosen simultaneously for all three strict margins. -/
namespace MSSC.Pack.Rates
variable {A B C P M d x y z c s : Nat}

structure Scale (A B C P : Nat) where
  x : Nat
  y : Nat
  z : Nat
  cx : Nat
  cy : Nat
  cz : Nat
  d : Nat
  M : Nat
  px : 0 < x
  py : 0 < y
  pz : 0 < z
  pcx : 0 < cx
  pcy : 0 < cy
  pcz : 0 < cz
  pd : 0 < d
  pm : 0 < M
  total : M = d+3*(x+y+z)
  ex : M = (cx+2)*x
  ey : M = (cy+2)*y
  ez : M = (cz+2)*z
  gx : lower cy cz y z P*(d+(x+y+z))^((x+y+z)*B) <
       upper cy cz y z P*d^((x+y+z)*B)
  gy : lower cz cx z x P*(d+(x+y+z))^((x+y+z)*A) <
       upper cz cx z x P*d^((x+y+z)*A)
  gz : lower cx cy x y P*(d+(x+y+z))^((x+y+z)*C) <
       upper cx cy x y P*d^((x+y+z)*C)

theorem divide (le : 3*x < M) (px : 0 < x) (h : x ∣ M) :
    ∃ c : Nat, 0 < c ∧ M = (c+2)*x := by
  have l : 3 ≤ M/x := (Nat.le_div_iff_mul_le px).mpr (Nat.le_of_lt le)
  exact ⟨M/x-2,by omega,by rw [Nat.sub_add_cancel (by omega : 2 ≤ M/x),Nat.div_mul_cancel h]⟩

theorem choose (px : 0 < x) (py : 0 < y) (pz : 0 < z) (es : s=x+y+z)
    (lx : s*(s*B) < 4*y*z*P) (ly : s*(s*A) < 4*z*x*P) (lz : s*(s*C) < 4*x*y*P) :
    Nonempty (Scale A B C P) := by
  subst s
  let s := x+y+z
  let L := 3*s+4*y*z*P*(3*s+s*(s*B))+4*z*x*P*(3*s+s*(s*A))+4*x*y*P*(3*s+s*(s*C))
  let M := x*y*z*(L+1)
  let d := M-3*s
  have big : L < M := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos px py) pz)
  have pm : 0 < M := Nat.zero_lt_of_lt big
  have t : 3*s < M := by unfold L at big; omega
  have pd : 0 < d := by unfold d; omega
  have et : M = d+3*s := by unfold d; omega
  obtain ⟨cx,pcx,ex⟩ := divide (M:=M) (by unfold s at t; omega) px
    (by exact ⟨y*z*(L+1),by unfold M; ac_rfl⟩)
  obtain ⟨cy,pcy,ey⟩ := divide (M:=M) (by unfold s at t; omega) py
    (by exact ⟨x*z*(L+1),by unfold M; ac_rfl⟩)
  obtain ⟨cz,pcz,ez⟩ := divide (M:=M) (by unfold s at t; omega) pz
    (by exact ⟨x*y*(L+1),by unfold M; ac_rfl⟩)
  unfold L at big
  unfold s at big et
  exact ⟨⟨x,y,z,cx,cy,cz,d,M,px,py,pz,pcx,pcy,pcz,pd,pm,et,ex,ey,ez,
    win pd pcy pcz ey ez (margin et (Nat.zero_lt_of_lt lx) lx (by omega)) pm,
    win pd pcz pcx ez ex (margin et (Nat.zero_lt_of_lt ly) ly (by omega)) pm,
    win pd pcx pcy ex ey (margin et (Nat.zero_lt_of_lt lz) lz (by omega)) pm⟩⟩

theorem rates (pa : 0 < A) (pb : 0 < B) (pc : 0 < C)
    (h : (A*B+B*C+C*A)^2 < 4*A*B*C*P) : Nonempty (Scale A B C P) := by
  rw [Nat.pow_two] at h
  refine choose (Nat.mul_pos pa pc) (Nat.mul_pos pb pc) (Nat.mul_pos pa pb)
    (show A*B+B*C+C*A=A*C+B*C+A*B by grind) ?_ ?_ ?_
  · have p := Nat.mul_lt_mul_of_pos_right h pb
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using p
  · have p := Nat.mul_lt_mul_of_pos_right h pa
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using p
  · have p := Nat.mul_lt_mul_of_pos_right h pc
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using p

end MSSC.Pack.Rates
