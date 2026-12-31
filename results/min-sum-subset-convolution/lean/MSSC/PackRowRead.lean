import MSSC.PackRowOrbit

/-! Every row, address lift and donor can be read in polynomial time
from the packed matrix and widths. These programs have constant
additional register count. -/
namespace MSSC.Edition2.Masks

variable {I J : Type} {S : Scope I} {D : Scope J} {q : J → I}
  {w t : I → Nat} {f : I → Nat → Nat}

theorem read_columns (width : Reads S w) (count : Reads S t)
    (W : Poly S.n w) (T : Poly S.n t)
    (body : Reads (S.pick t) (fun i => f i.1 (2^i.2.val))) :
    Reads S (fun x => columns (w x) (f x) (t x)) := by
  have ctx := View.pick S t
  have small : Poly (S.pick t).n (fun i => i.2.val) :=
    (T.view ctx).le fun i => Nat.le_of_lt i.2.isLt
  have pos := ((Reads.const _ 2).power ((width.view ctx).mul count.index)
    ((W.view ctx).mul small))
  exact count.sum (f:=fun i j => 2^(w i*j)*f i (2^j)) T (pos.mul body)

structure Orbit.Input (S : Scope I) (p : I → Orbit) : Prop where
  width : Reads S (fun x => (p x).w)
  code : Reads S (fun x => (p x).e)
  count : Reads S (fun x => (p x).t)
  length : Reads S (fun x => (p x).n)
  active : Reads S (fun x => (p x).s)
  W : Poly S.n (fun x => (p x).w)
  T : Poly S.n (fun x => (p x).t)
  N : Poly S.n (fun x => (p x).n)

namespace Orbit.Input

variable {p : I → Orbit} {x i j k : I → Nat} (a : Input S p)

include a

theorem view (ctx : View S D q) : Input D (fun y => p (q y)) :=
  ⟨a.width.view ctx,a.code.view ctx,a.count.view ctx,a.length.view ctx,a.active.view ctx,
   a.W.view ctx,a.T.view ctx,a.N.view ctx⟩

theorem size : Reads S (fun x => (p x).width) := a.active.ones a.length a.N

theorem cap : Poly S.n (fun x => (p x).width) := a.N.le fun _ => ones_le ..

theorem motion (idx : Reads S j) : Reads S (fun x => (p x).motion (j x)) :=
  a.length.gather a.active (Binary.action a.width a.code idx a.count a.W a.T) a.N

theorem matrix : Reads S (fun x => (p x).matrix) := by
  let t := fun x => (p x).t
  have ctx := View.pick S t
  have small : Poly (S.pick t).n (fun i => i.2.val) :=
    (a.T.view ctx).le fun i => Nat.le_of_lt i.2.isLt
  exact read_columns (f:=fun x => (p x).motion) a.size a.count a.cap a.T
    ((a.view ctx).motion ((Reads.const _ 2).power a.count.index small))

theorem degree : Reads S (fun y => (p y).degree) :=
  Gauss.read_rank a.size a.matrix a.count a.cap a.T

theorem height : Reads S (fun y => (p y).height) := a.size.sub a.degree

theorem row (value : Reads S x) (hx : ∀ y, x y < 2^(p y).width) :
    Reads S (fun y => (p y).row (x y)) :=
  Gauss.read_coset a.size a.matrix a.count a.cap a.T value hx

theorem key (value : Reads S x) (hx : ∀ y, x y < 2^(p y).width) :
    Reads S (fun y => (p y).key (x y)) :=
  Gauss.read_coord a.size a.matrix a.count a.cap a.T value hx

theorem value (row : Reads S i) (idx : Reads S k)
    (hi : ∀ y, i y < 2^(p y).height) (hk : ∀ y, k y < 2^(p y).degree) :
    Reads S (fun y => (p y).value (i y) (k y)) :=
  Gauss.read_word a.size a.matrix a.count a.cap a.T row idx hi hk

theorem address (idx : Reads S k) : Reads S (fun y => (p y).address (k y)) :=
  Gauss.read_lift a.size a.matrix a.count a.cap a.T idx

theorem donor (row : Reads S i) (idx : Reads S j) (hi : ∀ y, i y < 2^(p y).height) :
    Reads S (fun y => (p y).donor (i y) (j y)) :=
  (a.value row (.const _ 0) hi (fun _ => Nat.two_pow_pos _)).xor (a.motion idx)
    a.size a.cap (fun y => (p y).representative_lt (hi y)) (fun _ => motion_lt ..)

end Orbit.Input
end MSSC.Edition2.Masks
