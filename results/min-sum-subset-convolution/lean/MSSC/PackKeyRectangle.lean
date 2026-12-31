import MSSC.PackMatchingRun

/-! A single combinatorial key gives a Cartesian product of
occurrences. A missing side is allowed. The coordinates needed to
search for a mate are constant along the other side. -/
namespace MSSC.Edition2.Dense
open Block Contraction

variable {m d r : Nat} {p : Sheet m d r} {v : Pattern p}

structure Rectangle (v : Pattern p) where
  left : Nat
  right : Nat
  a : v.Address
  place : Fin left → Fin right → v.Place
  cut : Fin left → Fin right → v.Part
  valid : ∀ x y, v.active (place x y) a
  row : ∀ x y z, v.donor (place x y) a (cut x y) = v.donor (place x z) a (cut x z) ∧
    v.T (place x y) = v.T (place x z)
  col : ∀ x y z, v.B (place x z) (cut x z) = v.B (place y z) (cut y z) ∧
    v.maskMotion (place x z) a.val = v.maskMotion (place y z) a.val

namespace Rectangle
variable (u : Rectangle v)

def sample {k : Nat} (f : Fin k → Nat) :=
  if h : 0 < k then f ⟨0,h⟩ else 0

def X (x : Fin u.left) := sample fun y => v.donor (u.place x y) u.a (u.cut x y)
def Z (x : Fin u.left) := sample fun y => v.T (u.place x y)
def Y (y : Fin u.right) := sample fun x => v.B (u.place x y) (u.cut x y)
def shift (y : Fin u.right) := sample fun x => v.maskMotion (u.place x y) u.a.val

theorem bounded {k n : Nat} {f : Fin k → Nat} (h : ∀ y, f y < 2^n) :
    sample f < 2^n := by unfold sample;split;exact h _;exact Nat.two_pow_pos _

theorem X_lt (x : Fin u.left) : u.X x < 2^v.n := bounded fun _ => Pattern.donor_lt ..
theorem Z_lt (x : Fin u.left) : u.Z x < 2^v.n := bounded fun _ => Pattern.T_lt ..
theorem Y_lt (y : Fin u.right) : u.Y y < 2^v.n := bounded fun _ => Pattern.B_lt ..
theorem shift_lt (y : Fin u.right) : u.shift y < 2^v.n := bounded fun _ => Pattern.maskMotion_lt ..

theorem at_row (x : Fin u.left) (y : Fin u.right) :
    u.X x = v.donor (u.place x y) u.a (u.cut x y) ∧ u.Z x = v.T (u.place x y) := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
  simp only [X,Z,sample,dite_eq_left pos]
  exact u.row x _ y

theorem at_col (x : Fin u.left) (y : Fin u.right) :
    u.Y y = v.B (u.place x y) (u.cut x y) ∧
    u.shift y = v.maskMotion (u.place x y) u.a.val := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  simp only [Y,shift,sample,dite_eq_left pos]
  exact u.col _ x y

variable (o : Output) (l : Leg) (x : Fin u.left) (y : Fin u.right)

theorem label_lt :
    Trial.label v o l (u.place x y) u.a (u.cut x y) < Back.size o v l := by
  cases l
  · cases o <;> exact v.donor_lt _ _ _
  · cases o <;> exact v.B_lt _ _
  · cases o
    · exact (u.place x y).isLt
    · exact Pattern.T_lt ..

end Rectangle
end MSSC.Edition2.Dense
