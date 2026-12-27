import Lean
import Rows
/-! Untrusted witness generator. Its output consists solely of a binary tree of
natural-number literals. The kernel verifies the entire local rule separately. -/
namespace Grundy.Pack
open Lean Elab Term

inductive Tree where
  | leaf (r : Row)
  | node (pivot : Nat) (lo hi : Tree)

def Tree.get (t : Tree) (i : Nat) : Row :=
  match t with
  | .leaf r => r
  | .node k a b => if i < k then a.get i else b.get i

def assemble (a : Array Row) (w lo n : Nat) : Row :=
  match n with
  | 0 => if h : lo < a.size then a[lo] else empty
  | k+1 => let r := assemble a w lo k
           let s := assemble a w (lo+2^k) k
           ⟨r.a ||| (s.a <<< (w*2^k)), r.b ||| (s.b <<< (w*2^k))⟩

def guess (l : Nat) : Array Row := Id.run do
  let d := pitch l
  let w := sq d
  let mask := low w
  let mut res := #[]
  let mut prev := Array.replicate (side l) empty
  for i in [0:side l] do
    let liveRow := live l d i
    let mut cur := #[]
    let mut u := empty
    let mut v := empty
    for j in [0:side l] do
      let p := prev[j]?.getD empty
      let m := (liveRow >>> (w*j)) &&& mask
      let r := advance m p u v
      cur := cur.push r
      u := r
      v := p
    res := res.push (assemble cur w 0 9)
    prev := cur
  return res

def asExpr (a : Array Row) (lo n : Nat) : Expr :=
  match n with
  | 0 => let r := a[lo]?.getD empty
         mkApp (mkConst ``Tree.leaf) (mkApp2 (mkConst ``Row.mk) (mkNatLit r.a) (mkNatLit r.b))
  | k+1 => let mid := lo+2^k
           mkApp3 (mkConst ``Tree.node) (mkNatLit mid) (asExpr a lo k) (asExpr a mid k)

elab "candidate! " l:num : term => return asExpr (guess l.getNat) 0 9

def checkRow (l : Nat) (t : Tree) (i : Nat) : Bool :=
  law l (pitch l) i (t.get (i-1)) (t.get i)

def batch (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f (start+n) && batch f start n

end Grundy.Pack
