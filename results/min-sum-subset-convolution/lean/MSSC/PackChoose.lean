import MSSC.PackDemand

/-! Choose a common number of copies of the three factor lengths. -/
namespace MSSC.Pack.Rates
variable {A B C P M d s x y z c e : Nat}

theorem capacity (m : M=d+3*s) (u : M=(c+2)*x) (l : x ≤ s) :
    d+s ≤ c*x := by
  rw [Nat.add_mul] at u
  omega

theorem mean (m : M=(c+2)*x) (r y : Nat) : M*r*y = r*x*y*(c+2) := by
  rw [m]
  ac_rfl

namespace Scale
variable (F : Scale A B C P)

def plan (r : Nat) : Schedule where
  x := F.x
  y := F.y
  z := F.z
  cx := F.cx
  cy := F.cy
  cz := F.cz
  i := F.M*r*F.x
  j := F.M*r*F.y
  k := F.M*r*F.z
  hx := r*F.y*F.z
  hy := r*F.z*F.x
  hz := r*F.x*F.y
  d := F.d
  px := F.px
  py := F.py
  pz := F.pz
  pd := F.pd
  lx := capacity F.total F.ex (by omega)
  ly := capacity F.total F.ey (by omega)
  lz := capacity F.total F.ez (by omega)
  xk := mean F.ey _ _
  xj := by rw [mean F.ez]; ac_rfl
  yi := mean F.ez _ _
  yk := by rw [mean F.ex]; ac_rfl
  zj := mean F.ex _ _
  zi := by rw [mean F.ey]; ac_rfl

theorem factors (r : Nat) :
    (F.plan r).factors = F.M*r*(F.x+F.y+F.z) := by
  simp only [Schedule.factors,plan,Nat.mul_add]

end Scale

def startCost (D : Schedule) := 8*(D.d+D.total)^D.factors
def endCost (D : Schedule) := D.d^D.factors

structure Suitable (D : Schedule) (A B C P : Nat) : Prop where
  x : (startCost D)^B < D.bx^P * (endCost D)^B
  y : (startCost D)^A < D.byDim^P * (endCost D)^A
  z : (startCost D)^C < D.bz^P * (endCost D)^C

theorem positive (pc : 0 < c) (pe : 0 < e) (pd : 0 < d) :
    0 < lower c e y z P*(d+s)^(s*A) :=
  Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos pc) (Nat.pow_pos pe)))
    (Nat.pow_pos (by omega))

theorem chooseSchedule (pa : 0 < A) (pb : 0 < B) (pc : 0 < C)
    (h : (A*B+B*C+C*A)^2 < 4*A*B*C*P) :
    ∃ D : Schedule, Suitable D A B C P := by
  obtain ⟨F⟩ := rates pa pb pc h
  obtain ⟨n,_,⟨r,eq⟩,gx,gy,gz⟩ := simultaneous (a:=loss F.y F.z P B)
    (b:=loss F.z F.x P A) (c:=loss F.x F.y P C)
    (positive F.pcy F.pcz F.pd) (positive F.pcz F.pcx F.pd) (positive F.pcx F.pcy F.pd)
    F.gx F.gy F.gz (2*P) F.pm
  subst n
  refine ⟨F.plan r,?_⟩
  constructor <;> unfold startCost endCost <;> rw [F.factors]
  · exact retained F.pcy F.pcz (F.plan r).xk (F.plan r).xj gx
  · exact retained F.pcz F.pcx (F.plan r).yi (F.plan r).yk gy
  · exact retained F.pcx F.pcy (F.plan r).zj (F.plan r).zi gz

end MSSC.Pack.Rates
