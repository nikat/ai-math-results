import MSSC.PackRectangleRead

/-! Numerical residue keys inside a combinatorial rectangle.
A reserved value outside the residue range disables stationary
columns and columns outside a requested highest changed bit. -/
namespace MSSC.Edition2.Dense.Rectangle
open Block Contraction MSSC.Edition2.Sort Kron FloorFilter FloorFilter.Packed

variable {m d r : Nat} {p : Sheet m d r} {v : Pattern p}
    (u : Rectangle v) (t : Trial) (o : Output) (l : Leg) (emit : Bool) (e b : Nat)

def selected (s : Nat) := s ≠ 0 ∧ (emit = true ∨ s.log2 = b)

instance (s : Nat) : Decidable (selected emit b s) := by unfold selected;infer_instance

def query (x : Fin u.left) (k : Fin (4^t.cs.length)) :=
  Tags.residue (2^e) (((t.back v.n).Z (u.Z x)).1 + offset t.cs k.val - (t.first v.n (u.X x)).1)

def value (y : Fin u.right) :=
  Tags.residue (2^e) (t.second v.n (u.Y y)).1

def stored (y : Fin u.right) :=
  if selected emit b (u.shift y) then u.value t e y else 2^e

theorem residue_lt (e : Nat) (a : Int) : Tags.residue (2^e) a < 2^e := by
  have := Nat.two_pow_pos e
  have := Int.emod_lt_of_pos a (show 0 < (↑(2^e : Nat):Int) by omega)
  unfold Tags.residue
  omega

theorem stored_lt (y : Fin u.right) : u.stored t emit e b y < 2^(e+1) := by
  have := residue_lt e (t.second v.n (u.Y y)).1
  rw [stored,Nat.pow_succ]
  unfold value
  split <;> omega

def matching : Matching where
  left := u.left*4^t.cs.length
  b := ⟨u.right,e+1,u.stored t emit e b,u.stored_lt t emit e b⟩
  ask i := u.query t e (leftFin i) (rightFin i)
  item i y := (Trial.label v o l (u.place (leftFin i) y) u.a (u.cut (leftFin i) y),
    -t.weight v (u.place (leftFin i) y) u.a (u.cut (leftFin i) y))

theorem bounded_match :
    (u.matching t o l emit e b).Bounded emit (if emit then Back.size o v l else 1) := by
  constructor
  · intro h;rw [h];exact Nat.zero_lt_succ _
  · intro h x y
    rw [ite_eq_left h]
    exact u.label_lt o l (leftFin x) y

theorem equal_residue (Q : Nat) (pos : 0 < Q) (X Y Z W : Int) :
    Tags.residue Q Y = Tags.residue Q (Z+W-X) ↔ ExactFilter.hit Q (X+Y-Z-W) := by
  have ne : (Q:Int) ≠ 0 := by omega
  have h := Int.emod_nonneg Y ne
  have a := Int.emod_nonneg (Z+W-X) ne
  have r : Tags.residue Q Y = Tags.residue Q (Z+W-X) ↔
      Y % (Q:Int) = (Z+W-X) % (Q:Int) := by unfold Tags.residue;omega
  rw [r,Int.emod_eq_emod_iff_emod_sub_eq_zero,ExactFilter.hit,decide_eq_true_eq,
    ← Int.natCast_dvd_natCast,Int.dvd_natAbs,Int.dvd_iff_emod_eq_zero,
    show Y-(Z+W-X) = X+Y-Z-W by omega]

def test (c : v.Place) (a : v.Address) (z : v.Part) (k : Fin (4^t.cs.length)) :=
  selected emit b (v.maskMotion c a.val) ∧
    ExactFilter.hit (2^e) ((t.event v c a z).atWidth v.n t.g - ↑(offset t.cs k.val))

instance (c : v.Place) (a : v.Address) (z : v.Part) (k : Fin (4^t.cs.length)) :
    Decidable (test (v:=v) t emit e b c a z k) := by unfold test;infer_instance

theorem compare (x : Fin u.left) (y : Fin u.right) (k : Fin (4^t.cs.length)) :
    u.stored t emit e b y = u.query t e x k ↔
    test (v:=v) t emit e b (u.place x y) u.a (u.cut x y) k := by
  have low : u.query t e x k < 2^e := residue_lt _ _
  rw [stored,(u.at_col x y).2,test]
  split
  next a =>
    rw [and_iff_right a,query,value,equal_residue _ (Nat.two_pow_pos _),t.keys,
      (u.at_row x y).1,(u.at_row x y).2,(u.at_col x y).1]
    rfl
  next a => exact iff_of_false (Nat.ne_of_gt low) (fun h => a h.1)

end MSSC.Edition2.Dense.Rectangle
