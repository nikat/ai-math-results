import Transfer
import Coordinates

namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {L b X Y i j p r x y : Int}

theorem windowA (hl : 3 ≤ L) (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Window L) (hX : 0 ≤ X ∧ X < b) (hY : 0 ≤ Y ∧ Y < b)
    (hx : 0 ≤ loc b X i j) (hy : loc b X i j + 2 ≤ loc b Y j i)
    (hi : i+2*L < lim L) (hj : j+2 < lim L) :
    shiftEq b p r (loc b X i j) (loc b Y j i) := by
  have hd := diff b X Y i j
  have hv := full_value (by omega : 5 ≤ b) hx (by omega : 0 ≤ loc b Y j i)
  subst b
  have g := guard_right hl hX hY (by omega : 2 ≤ Y-X+(2*L-1-2)*(i-j))
  have li := above_bottom hl hY (by omega : j < lim L) (by omega : 0 ≤ loc (2*L-1) Y j i)
  have lj := above_bottom hl hX (by omega : i < lim L) hx
  rw [sg_here] at hv
  have t := (w X Y i j hX hY ⟨li,by omega⟩ ⟨lj,by omega⟩).1 hi hj g hv
  unfold shiftEq
  rw [sg_here,t,←sg_here]
  congr 1 <;> simp only [loc,Int.mul_add] <;> omega

theorem windowB (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Window L) (hX : 0 ≤ X ∧ X < b) (hY : 0 ≤ Y ∧ Y < b)
    (g : condB L i j) (hi : i+(2*L+2) < lim L) (hj : j+(2*L+2) < lim L) :
    shiftEq b (p+r) (p+r) (loc b X i j) (loc b Y j i) := by
  subst b
  have t := (w X Y i j hX hY ⟨by have := g.1; omega,by omega⟩
    ⟨by have := g.2.1; omega,by omega⟩).2 hi hj g
  unfold shiftEq
  rw [sg_here,t,←sg_here]
  congr 1 <;> simp only [loc,Int.mul_add] <;> omega

theorem nearA (hl : 3 ≤ L) (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Window L) (hx : 0 ≤ x) (hx' : x < b+2) (hy : x+2 ≤ y)
    (cap : y ≤ b*(3*L)) : shiftEq b p r x y := by
  have hb : 5 ≤ b := by omega
  obtain ⟨X,Y,i,j,hX,hY,rfl,rfl⟩ := cover hb x y
  have top := height_bound hb e hx cap hX.2 hY.1
  have d := diff b X Y i j
  have ji := right_index hb hX hY (by omega : 2 ≤ Y-X+(b-2)*(i-j))
  have bot : j ≤ 0 := by
    apply Classical.byContradiction
    intro hp
    have t := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ j) (by omega : 0 ≤ b)
    rw [Int.mul_one] at t
    unfold loc at hx'
    omega
  apply windowA hl e ep er w hX hY hx hy <;> unfold lim <;> omega

theorem stripA (hl : 3 ≤ L) (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Window L) (hx : 0 ≤ x) (hx' : x < b+2) (hy : x+2 ≤ y) :
    shiftEq b p r x y := by
  by_cases small : y ≤ b*(3*L)
  · exact nearA hl e ep er w hx hx' hy small
  have hb : 5 ≤ b := by omega
  have sb := Int.mul_le_mul_of_nonneg_left (by omega : 3 ≤ L) (by omega : 0 ≤ b)
  have t := Int.mul_le_mul_of_nonneg_left (by omega : x+p ≤ 10*L) (by omega : 0 ≤ b)
  have t' := Int.mul_le_mul_of_nonneg_left (by omega : x ≤ 2*L) (by omega : 0 ≤ b)
  rw [Int.mul_left_comm b 10] at t
  have er0 := er
  rw [Int.mul_left_comm b 2] at t' er
  rw [Int.mul_left_comm b 3] at small
  have a := nearA hl e ep er0 w hx hx' (by rw [Int.mul_left_comm b 3]; omega : x+2 ≤ b*(3*L)) (Int.le_refl _)
  rw [Int.mul_left_comm b 3] at a
  unfold shiftEq at *
  rw [sat hb x y (3*(b*L)) (by omega) (by omega),
      sat hb (x+p) (y+r) (3*(b*L)+r) (by omega) (by omega)]
  exact a


theorem stripA' (hl : 3 ≤ L) (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Window L) (hx : b+2 ≤ x) (hx' : x < p+(p+r)+(b+2))
    (hy : x+2 ≤ y) (hy' : y < x+b) : shiftEq b p r x y := by
  have hb : 5 ≤ b := by omega
  obtain ⟨X,Y,i,j,hX,hY,rfl,rfl⟩ := cover hb x y
  have d := diff b X Y i j
  have ji := right_index hb hX hY (by omega : 2 ≤ Y-X+(b-2)*(i-j))
  have k : i-j ≤ 2 := by
    apply Classical.byContradiction
    intro h
    have t := Int.mul_le_mul_of_nonneg_left (by omega : 3 ≤ i-j) (by omega : 0 ≤ b-2)
    omega
  have top : j ≤ 2*L+6 := by
    apply Classical.byContradiction
    intro h
    have t := Int.mul_le_mul_of_nonneg_left (by omega : 2*L+7 ≤ j) (by omega : 0 ≤ b)
    rw [Int.mul_add] at t
    unfold loc at hx'
    omega
  apply windowA hl e ep er w hX hY (by omega) hy <;> unfold lim <;> omega

theorem stripB (hl : 3 ≤ L) (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Window L) (hx : p ≤ x) (hx' : x < 2*p+b)
    (hy : x ≤ y) (hy' : y < x+(r-p)+2) : shiftEq b (p+r) (p+r) x y := by
  have hb : 5 ≤ b := by omega
  obtain ⟨X,Y,i,j,hX,hY,rfl,rfl⟩ := cover hb x y
  have d := diff b X Y i j
  have lo : -1 ≤ i-j := by
    apply Classical.byContradiction
    intro h
    have t := Int.mul_le_mul_of_nonneg_left (by omega : i-j ≤ -2) (by omega : 0 ≤ b-2)
    rw [Int.mul_neg] at t
    omega
  have up : i-j < 2*L := by
    apply Classical.byContradiction
    intro h
    have t := Int.mul_le_mul_of_nonneg_left (by omega : 2*L ≤ i-j) (by omega : 0 ≤ b-2)
    rw [Int.sub_mul] at t
    omega
  unfold loc at hx hx'
  have lj : 2 ≤ j := by
    apply Classical.byContradiction
    intro h
    have t := Int.mul_le_mul_of_nonneg_left (by omega : j ≤ 1) (by omega : 0 ≤ b)
    rw [Int.mul_one] at t
    omega
  have li : 2 ≤ i := by
    apply Classical.byContradiction
    intro h
    have t := Int.mul_le_mul_of_nonneg_left (by omega : j ≤ 2) (by omega : 0 ≤ b)
    omega
  have top : j ≤ 8 := by
    apply Classical.byContradiction
    intro h
    have t := Int.mul_le_mul_of_nonneg_left (by omega : 9 ≤ j) (by omega : 0 ≤ b)
    omega
  apply windowB e ep er w hX hY ⟨li,lj,by omega,by omega⟩ <;> unfold lim <;> omega

theorem global_window (hl : 3 ≤ L) (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Window L) : Periodic b p r := by
  have h := Int.mul_le_mul_of_nonneg_left (by omega : 6 ≤ 2*L) (by omega : 0 ≤ b)
  exact reduceD (by omega) (by omega) (by omega)
    (fun _ _ => stripA hl e ep er w)
    (fun _ _ => stripA' hl e ep er w)
    (fun _ _ => stripB hl e ep er w)
end Grundy
