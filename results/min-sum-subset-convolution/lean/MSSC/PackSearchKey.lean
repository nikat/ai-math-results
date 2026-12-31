import MSSC.PackRectangleLoop
import MSSC.PackSliceSuffix
import MSSC.PackSliceTileBounds
import MSSC.PackMixedRadix

/-! The loop index consists of an address, split digits, outer and
local join keys, the ordinary partner, and the local suffix cuts.
No cell multiplicity is removed by giving a key this meaning. -/
namespace MSSC.Edition2.Dense
open Block Masks Join Kron Covering.Quota

variable {m d r : Nat} {p : Sheet m d r} {v : Pattern p}

@[ext] structure SearchKey (v : Pattern p) where
  adr : Fin (2^v.t-1)
  splits : Word r v.b
  outer : Fin (2^v.z.n)
  inner : Word (2^m) v.b
  partner : Fin (ways v.D v.Y)
  cuts : p.Cuts v.b

namespace SearchKey

def count (v : Pattern p) :=
  (2^v.t-1)*r^v.b * (2^v.z.n*(2^m)^v.b) * ways v.D v.Y * p.cuts^v.b

theorem count_eq (v : Pattern p) : count v = v.keys := by
  rw [count,Pattern.keys,Nat.pow_add,← Nat.pow_mul]

def get (i : Fin (count v)) : SearchKey v :=
  let j := leftFin i
  let k := leftFin j
  ⟨leftFin (leftFin k),Little.digits (rightFin (leftFin k)),
    leftFin (rightFin k),Little.digits (rightFin (rightFin k)),rightFin j,Little.digits (rightFin i)⟩

variable (w : SearchKey v)

def index : Fin (count v) :=
  pairFin (pairFin (pairFin (pairFin w.adr (Little.code w.splits))
    (pairFin w.outer (Little.code w.inner))) w.partner) (Little.code w.cuts)

theorem get_index : get w.index = w := by
  simp only [get,index,leftFin_pairFin,rightFin_pairFin,Little.digits_code]

theorem index_get (i : Fin (count v)) : (get i).index = i := by
  simp only [get,index,Little.code_digits,pairFin_eta]
  exact pairFin_eta i

def a : v.Address := ⟨w.adr.val+1,by have := w.adr.isLt;omega⟩
def front := slice v.z (v.delta w.a.val) w.outer.val
def addr (j : Fin v.b) := Little.addr p.L.t (v.localCode w.a.val) j
def tile (j : Fin v.b) := p.tile (w.addr j) (w.inner j)
def lhs (j : Fin v.b) := (w.tile j).left
def rhs (j : Fin v.b) := (w.tile j).right

def left := w.front.left * Radix.size w.lhs * ways (v.D-v.Y) v.X
def right := w.front.right * Radix.size w.rhs
abbrev L := Fin w.left
abbrev R := Fin w.right

def entry (x : w.L) := leftFin (leftFin x)
def column (y : w.R) := leftFin y
def ordinary (x : w.L) := suffix v.D v.X v.Y w.partner (rightFin x)
def X (x : w.L) : Radix.Digits w.lhs := Radix.unindex (rightFin (leftFin x))
def Y (y : w.R) : Radix.Digits w.rhs := Radix.unindex (rightFin y)
def head (x : w.L) (y : w.R) : v.Front :=
  w.front.cell w.outer.isLt rfl (w.entry x) (w.column y)

variable (cap : p.L.need+p.L.q ≤ m)

include cap in
def blocks (x : w.L) (y : w.R) : p.Tests v.b :=
  fun j => p.tileCell cap (w.addr j) (w.splits j) (w.inner j) (w.X x j) (w.Y y j)

def place (x : w.L) (y : w.R) : v.Place :=
  pairFin (pairFin (w.head x y).index (Little.code (w.blocks cap x y))) (w.ordinary x).1

def cut (x : w.L) : v.Part := pairFin (w.ordinary x).2 (Little.code w.cuts)

end SearchKey
end MSSC.Edition2.Dense
