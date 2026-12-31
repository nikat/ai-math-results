import MSSC.PackPairing
import MSSC.PackScatter
import MSSC.PackAccess

/-! Each position of an input stream carries its original destination.
A selected destination gives an ordinary trilinear pairing. This
remains true when the same position occurs under several labels. -/
namespace MSSC.Edition2.Dense
open Kron MSSC.Edition2.Suffix

structure Bundle (a m : Nat) where
  n : Nat
  item : Fin n → Record a m
  dest : Fin n → Nat

namespace Bundle
variable {a b c m : Nat} (x : Bundle a m) (y : Bundle b m) (z : Bundle c m)
    (Q : Nat) (T : Tensor3 a b c) (d : Nat) (j : Nat)

def list := List.ofFn x.item

def gate (x : Record a m) (atJ : Prop) [Decidable atJ] : Record a m :=
  (x.1,x.2.1,x.2.2.1,if atJ then x.2.2.2 else 0)

def select : Bundle a m :=
  ⟨x.n,fun i => gate (x.item i) (x.dest i = j),x.dest⟩

def flip : Bundle a m :=
  ⟨x.n,fun i => dual d (x.item i),x.dest⟩

theorem flip_list : (x.flip d).list = x.list.map (dual d) := by
  simp only [flip,list,List.map_ofFn,Function.comp_def]

theorem flip_select : (x.flip d).select j = (x.select j).flip d := rfl

def emit (i : Fin z.n) : Nat × Int :=
  (z.dest i,(z.item i).2.2.2*answer Q T x.list y.list d (z.item i).1
    (z.item i).2.1 (z.item i).2.2.1)

def writes := List.ofFn (emit x y z Q T d)

theorem length : (writes x y z Q T d).length = z.n := List.length_ofFn

theorem dot :
    Scatter.sum (writes x y z Q T d) j =
      probe Q T d x.list y.list (z.select j).list := by
  simp only [Scatter.sum,writes,List.map_ofFn,emit,probe,list,select,gate,Function.comp_def]
  apply congrArg List.sum
  apply congrArg List.ofFn
  funext i
  change (if z.dest i = j then (z.item i).2.2.2 * _ else (0:Int)) =
    (if z.dest i = j then (z.item i).2.2.2 else 0) * _
  split <;> first | rfl | exact (Int.zero_mul _).symm

theorem dot_first :
    Scatter.sum (writes y (z.flip d) (x.flip d) Q (fun u v w => T w u v) d) j =
      probe Q T d (x.select j).list y.list z.list := by
  rw [dot,flip_select,flip_list,flip_list,free_first Q T d]

theorem dot_second :
    Scatter.sum (writes (z.flip d) x (y.flip d) Q (fun u v w => T v w u) d) j =
      probe Q T d x.list (y.select j).list z.list := by
  rw [dot,flip_select,flip_list,flip_list,free_second Q T d]

end Bundle
end MSSC.Edition2.Dense
