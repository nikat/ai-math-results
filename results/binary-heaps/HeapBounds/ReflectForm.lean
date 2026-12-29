import HeapBounds.PrefixMarginal

/-! Integer affine arithmetic on the two child-word laws. A root-only
term is carried separately from both variable-price polynomials. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation.Routing.Fast
open Guard Guard.Letter Guard.Mark

inductive I where
  | nil
  | node (n : ℤ) (l r : I)

namespace I

def mul (a : ℤ) : I → I
  | nil => nil
  | node x l r => node (a*x) (mul a l) (mul a r)

def add : I → I → I
  | nil, u => u
  | node x l r, nil => node x l r
  | node x l r, node y p q => node (x+y) (add l p) (add r q)

def before (a : Letter) (x : I) : I :=
  match a with
  | L => node 0 x nil
  | H => node 0 nil x

def mono (n : ℤ) : Guard.Word → I
  | [] => node n nil nil
  | a::w => before a (mono n w)

def zero : I → Bool
  | nil => true
  | node x l r => decide (x=0) && zero l && zero r

def agrees (a b : ℤ) : I → I → Bool
  | nil,u => zero u
  | node x l r,nil => zero (node x l r)
  | node x l r,node y p q => decide (a*x=b*y) && agrees a b l p && agrees a b r q

def edges : List Entry → I
  | [] => nil
  | e::t =>
    let w := decode 11 e.1
    add (add (mono e.2 w) (mono (-e.2) w.dropLast)) (edges t)

end I

structure Form where
  n : ℤ
  root : ℤ
  left : I
  right : I

def base (n : ℤ) : Form := ⟨n,0,.node n .nil .nil,.node n .nil .nil⟩

def nothing : Form := ⟨0,0,.nil,.nil⟩

def join (x y : Form) : Form :=
  ⟨x.n+y.n,x.root+y.root,x.left.add y.left,x.right.add y.right⟩

def weight (q : ℤ) (x : Form) : Form :=
  ⟨q*x.n, q*x.root,I.mul q x.left,I.mul q x.right⟩

def branch (q c : ℤ) (i : Bool) (a : Letter) (x : Form) : Form :=
  ⟨q*x.n, q*x.root + c*x.n,
   I.mul q (cond i x.left (I.before a x.left)),
   I.mul q (cond i (I.before a x.right) x.right)⟩

def den (m : ℕ) := 2*(2*m+1)*(m-1)

def route (m : ℕ) (x : Mark → Form) (t : Mark) (a : Letter) : Form :=
  let z : ℤ := m-1
  let n : ℤ := 2*m+1
  let p : ℤ := 2*m-1
  let d : ℤ := 2*n*z
  match t, a with
  | U, H => join (branch (n*z) d false H (x (.D false)))
                   (branch (n*z) d true H (x (.D true)))
  | U, L =>
    let c : ℤ := 2*m*z
    join (join (branch c c false L (x U)) (branch z (2*z) false H (x (.D false))))
         (join (branch c c true L (x U)) (branch z (2*z) true H (x (.D true))))
  | D i, H => branch d d i H (x (.D i))
  | D i, L => join (branch (4*m*z) 0 i L (x U)) (branch (2*z) (2*z) i H (x (.D i)))
  | E i, H => branch d (cond i (d+d) d) i H (x (.E i))
  | E false, L =>
    join (join (branch (p*(2*m)) 0 false L (x (.D false)))
               (branch (-2*p) 0 false H (x (.D false))))
         (branch (4*z) (2*z) false H (x (.E false)))
  | E true, L =>
    join (branch (2*p*z) 0 true L (x (.D false)))
         (branch (4*z) (6*z) true H (x (.E true)))

def walk (m : ℕ) : I → Mark → Form
  | .nil, _ => nothing
  | .node n l r, t => join (base n)
     (join (route m (walk m l) t L) (route m (walk m r) t H))

def difference (m : ℕ) (input : I) : Form :=
  let x := walk m input
  let p : ℤ := 2*m-1
  let y := join (weight (-p) (x (.D false)))
     (join (weight (m-1) (x (.E false))) (weight m (x (.E true))))
  {y with root := y.root + p*(x (.D false)).n}

def read (m k : ℕ) : List (Truncation.Routing.Word × ℕ) → I
  | [] => .nil
  | e::t =>
    let w := Payload.letters e.1
    let n := e.2 * (den m)^(k-w.length)
    I.add (I.mono n w) (read m k t)

def discard : I → I
  | .nil => .nil
  | .node _ l r => .node 0 l r

def source (m k : ℕ) (g : Truncation.Routing.Fast.Tree) (p : Phase) :=
  let x := read m k (report g 13)
  match p with
  | .formation => I.before L x
  | .firstVisit => discard x

def test (m k : ℕ) (g : Truncation.Routing.Fast.Tree) (p : Phase)
    (a b : Basis) (u v : ℕ) : Bool :=
  let x := source m k g p
  let y := difference m x
  let scale : ℤ := 2^112 * (den m:ℤ)^k *
    (match p with | .formation => (den m:ℤ) | .firstVisit => 1) * (2*(m:ℤ)-1)
  decide (y.root * v = scale * u) &&
    I.agrees a.den scale y.left (I.edges a.data) &&
    I.agrees b.den scale y.right (I.edges b.data)

end HeapBounds.TermCheck.PrefixData.Reflect
