import MSSC.PackRectangleFeed

/-! The count and refund modes share the same list geometry.
Only a full-precision refund is charged for its matching pairs. -/
namespace MSSC.Edition2.Dense.Rectangle
open Block Contraction Kron FloorFilter.Packed MSSC.Edition2.Sort

variable {m d r : Nat} {p : Sheet m d r} {v : Pattern p}
    (u : Rectangle v) (t : Trial) (o : Output) (l : Leg) (emit : Bool) (e b : Nat)

abbrev FunctionOn (v : Pattern p) := v.Place → v.Address → v.Part → Int

def sum (f : FunctionOn v) :=
  total u.left fun x => total u.right fun y => f (u.place x y) u.a (u.cut x y)

def totalHits (c : v.Place) (a : v.Address) (z : v.Part) :=
  total (4^t.cs.length) fun k => if test (v:=v) t emit e b c a z k then 1 else 0

def paid (j : Nat) (c : v.Place) (a : v.Address) (z : v.Part) :=
  total (4^t.cs.length) fun k =>
    if test (v:=v) t emit e b c a z k then
      Matching.contribution emit j (Trial.label v o l c a z,-t.weight v c a z)
    else 0

def price := (u.matching t o l emit e b).price emit

theorem answered (j : Nat) :
    (u.matching t o l emit e b).answer emit j =
      u.sum (paid (v:=v) t o l emit e b j) := by
  rw [Matching.answer]
  change (total (u.left*4^t.cs.length) fun i => total u.right fun y =>
    if u.stored t emit e b y = u.query t e (leftFin i) (rightFin i) then
      Matching.contribution emit j (Trial.label v o l (u.place (leftFin i) y) u.a
        (u.cut (leftFin i) y),-t.weight v (u.place (leftFin i) y) u.a (u.cut (leftFin i) y))
    else 0) = _
  rw [total_pair]
  apply total_congr
  intro x
  rw [total_flip]
  simp only [paid,leftFin_pairFin,rightFin_pairFin,compare]

theorem hits :
    (u.matching t o l emit e b).hits = u.sum (totalHits (v:=v) t emit e b) := by
  change (total (u.left*4^t.cs.length) fun i => total u.right fun y =>
    if u.stored t emit e b y = u.query t e (leftFin i) (rightFin i) then 1 else 0) = _
  rw [total_pair]
  apply total_congr
  intro x
  rw [total_flip]
  simp only [totalHits,leftFin_pairFin,rightFin_pairFin,compare]

theorem cost :
    (↑(u.price t o l emit e b) : Int) = ↑u.right +
      (if emit then ↑(u.left*4^t.cs.length)+u.sum (totalHits (v:=v) t emit e b)
      else 2*↑(u.left*4^t.cs.length)) := by
  rw [price,Matching.cost,hits]
  rfl

end MSSC.Edition2.Dense.Rectangle
