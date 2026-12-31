import MSSC.PackSchedule

/-! The staggered short lengths give equal common inputs at each
pivot. Only one short length is a full level ahead at a boundary. -/
namespace MSSC.Pack.Schedule
variable (D : Schedule) (l r s t : Nat) {q : Nat}

def pivotX (h : D.wx ∣ q) :
    Step (frame (2*q) (D.ux*r) s t (D.second l))
      (frame q (D.wx*r) s t (D.start l)) := by
  have eq : D.x*l+D.y*l+D.z*l ≤ D.total*D.up l := by
    rw [← Nat.add_mul,← Nat.add_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt (D.up_gt l))
  have a := Nat.le_trans eq (D.space D.ly l)
  have b := Nat.le_trans eq (D.space D.lz l)
  rw [Nat.add_right_comm (D.x*l)] at b
  have R := wheelStage a b (Nat.mul_pos D.py (Nat.succ_pos _))
    (Nat.mul_pos D.pz (Nat.succ_pos _)) (mean_le D.xk) (mean_le D.xj)
    (D.y*D.up l) (D.z*l) D.i r s t h
  rw [← Nat.mul_add D.z l,← Nat.mul_add D.y l] at R
  exact R

def pivotY (h : D.wy ∣ q) :
    Step (frame (2*q) r (D.uy*s) t (D.third l))
      (frame q r (D.wy*s) t (D.second l)) := by
  have eq : D.y*D.up l+D.z*l+D.x*l ≤ D.total*D.up l := by
    have a := Nat.mul_le_mul_left D.x (Nat.le_of_lt (D.up_gt l))
    have b := Nat.mul_le_mul_left D.z (Nat.le_of_lt (D.up_gt l))
    unfold total
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have a := Nat.le_trans eq (D.space D.lz l)
  have b := Nat.le_trans eq (D.space D.lx l)
  rw [Nat.add_right_comm (D.y*D.up l)] at b
  have R := wheelStage a b (Nat.mul_pos D.pz (Nat.succ_pos _))
    (Nat.mul_pos D.px (Nat.succ_pos _)) (mean_le D.yi) (mean_le D.yk)
    (D.z*D.up l) (D.x*l) D.j s t r h
  rw [← Nat.mul_add D.x l,← Nat.mul_add D.z l] at R
  exact wheelReverse R

def pivotZ (h : D.wz ∣ q) :
    Step (frame (2*q) r s (D.uz*t) (D.start (D.up l)))
      (frame q r s (D.wz*t) (D.third l)) := by
  have eq : D.z*D.up l+D.x*l+D.y*D.up l ≤ D.total*D.up l := by
    have a := Nat.mul_le_mul_left D.x (Nat.le_of_lt (D.up_gt l))
    unfold total
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have a := Nat.le_trans eq (D.space D.lx l)
  have b := Nat.le_trans (Nat.le_trans eq
    (Nat.mul_le_mul_left D.total (Nat.le_of_lt (D.up_gt (D.up l))))) (D.space D.ly (D.up l))
  rw [Nat.add_right_comm (D.z*D.up l)] at b
  have R := wheelStage a b (Nat.mul_pos D.px (Nat.succ_pos _))
    (Nat.mul_pos D.py (Nat.succ_pos _)) (mean_le D.zj) (mean_le D.zi)
    (D.x*D.up l) (D.y*D.up l) D.k t r s h
  rw [← Nat.mul_add D.y (D.up l),← Nat.mul_add D.x l] at R
  exact wheelReverse (wheelReverse R)

def round (h : D.demand ∣ q) :
    Step (frame (8*q) (D.ux*r) (D.uy*s) (D.uz*t) (D.start (D.up l)))
      (frame q (D.wx*r) (D.wy*s) (D.wz*t) (D.start l)) := by
  have x : D.wx ∣ q :=
    Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)) h
  have y : D.wy ∣ 2*q :=
    Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left _ _)
      (Nat.dvd_mul_right _ _)) h) (Nat.dvd_mul_left q 2)
  have z : D.wz ∣ 2*(2*q) :=
    Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left _ _) h)
      (Nat.dvd_trans (Nat.dvd_mul_left q 2) (Nat.dvd_mul_left (2*q) 2))
  have p := ((D.pivotZ l (D.ux*r) (D.uy*s) t z).trans
    (D.pivotY l (D.ux*r) s (D.wz*t) y)).trans (D.pivotX l r (D.wy*s) (D.wz*t) x)
  rw [show 8*q=2*(2*(2*q)) by omega]
  exact p

end MSSC.Pack.Schedule
