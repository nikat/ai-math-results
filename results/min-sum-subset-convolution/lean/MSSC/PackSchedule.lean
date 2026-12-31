import MSSC.PackWheel

/-! All dimensions of the finite three-pivot schedule. The level grows
by a positive integral amount even when the quotient is exact. -/
namespace MSSC.Pack
open Exchange

structure Schedule where
  x : Nat
  y : Nat
  z : Nat
  cx : Nat
  cy : Nat
  cz : Nat
  i : Nat
  j : Nat
  k : Nat
  hx : Nat
  hy : Nat
  hz : Nat
  d : Nat
  px : 0 < x
  py : 0 < y
  pz : 0 < z
  pd : 0 < d
  lx : d+(x+y+z) ≤ cx*x
  ly : d+(x+y+z) ≤ cy*y
  lz : d+(x+y+z) ≤ cz*z
  xk : k = hx*(cy+2)
  xj : j = hx*(cz+2)
  yi : i = hy*(cz+2)
  yk : k = hy*(cx+2)
  zj : j = hz*(cx+2)
  zi : i = hz*(cy+2)

namespace Schedule
variable (D : Schedule)

def total := D.x+D.y+D.z
def factors := D.i+D.j+D.k
def delta (l : Nat) := D.total*l/D.d+1
def up (l : Nat) := l+D.delta l

def wx := width D.cy D.cz D.k D.j D.hx
def wy := width D.cz D.cx D.i D.k D.hy
def wz := width D.cx D.cy D.j D.i D.hz
def ux := cost D.cy D.cz D.k D.j
def uy := cost D.cz D.cx D.i D.k
def uz := cost D.cx D.cy D.j D.i
def demand := D.wx*D.wy*D.wz

def bx := D.wx/D.ux
def byDim := D.wy/D.uy
def bz := D.wz/D.uz

def start (l : Nat) :=
  wheel D.i D.j D.k (D.y*D.up l) (D.z*l) (D.z*l) (D.x*l) (D.x*l) (D.y*l)
def second (l : Nat) :=
  wheel D.i D.j D.k (D.y*D.up l) (D.z*l) (D.z*D.up l) (D.x*l) (D.x*l) (D.y*D.up l)
def third (l : Nat) :=
  wheel D.i D.j D.k (D.y*D.up l) (D.z*D.up l) (D.z*D.up l) (D.x*l)
    (D.x*D.up l) (D.y*D.up l)

theorem up_gt (l : Nat) : l < D.up l := Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem space {c p : Nat} (h : D.d+D.total ≤ c*p) (l : Nat) :
    D.total*D.up l ≤ c*(p*D.delta l) := by
  have bound : D.total*l < D.d*D.delta l := by
    rw [Nat.mul_comm D.d]
    exact (Nat.div_lt_iff_lt_mul D.pd).mp (Nat.lt_succ_self _)
  rw [up,Nat.mul_add,← Nat.mul_assoc c p]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [Nat.add_mul]
  exact Nat.add_le_add_right (Nat.le_of_lt bound) _

theorem mean_le {n h c : Nat} (e : n = h*(c+2)) : h ≤ n :=
  e.symm ▸ Nat.le_mul_of_pos_right h (Nat.succ_pos _)

theorem cx_pos : 0 < D.cx := Nat.pos_of_mul_pos_right
  (Nat.lt_of_lt_of_le (by have := D.pd; omega) D.lx)
theorem cy_pos : 0 < D.cy := Nat.pos_of_mul_pos_right
  (Nat.lt_of_lt_of_le (by have := D.pd; omega) D.ly)
theorem cz_pos : 0 < D.cz := Nat.pos_of_mul_pos_right
  (Nat.lt_of_lt_of_le (by have := D.pd; omega) D.lz)

theorem cost_pos : 0 < D.ux ∧ 0 < D.uy ∧ 0 < D.uz :=
  ⟨Nat.mul_pos (Nat.pow_pos D.cy_pos) (Nat.pow_pos D.cz_pos),
   Nat.mul_pos (Nat.pow_pos D.cz_pos) (Nat.pow_pos D.cx_pos),
   Nat.mul_pos (Nat.pow_pos D.cx_pos) (Nat.pow_pos D.cy_pos)⟩

theorem count_pos {n h c : Nat} (e : n = h*(c+2)) : 0 < count c n h :=
  Nat.mul_pos ((Covering.Quota.ways_pos _ _).mpr (mean_le e)) (Nat.pow_pos (Nat.succ_pos _))

theorem demand_pos : 0 < D.demand :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (count_pos D.xk) (count_pos D.xj))
    (Nat.mul_pos (count_pos D.yi) (count_pos D.yk))) (Nat.mul_pos (count_pos D.zj) (count_pos D.zi))

theorem fits (w u a : Nat) : u*(w/u)^(a+1) ≤ w*(w/u)^a := by
  rw [Nat.pow_succ,Nat.mul_comm ((w/u)^a),← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)

end Schedule
end MSSC.Pack
