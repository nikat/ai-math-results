import DualColoring.MachineCore

/-! A bounded arithmetic variant. The third operand bounds growing
operations. Polynomial bounds are generated from static exponents. -/
namespace DualColoring.Uniform.Bounded
open Machine (Val Op Enc put)
open Binary RAM RAM.Word Square Convolution

def act (a b c : Val) : Op → Val
  | .plus => .num (min (a.n + b.n) c.n)
  | .times => .num (min (a.n * b.n) c.n)
  | .pow2 => .num (min (2^a.n) c.n)
  | op => op.act a b c

inductive Code : Bool → Type where
  | arg {b} : Code b
  | lit {b} (i : Nat) : Code b
  | bound {b} (d : Nat) : Code b
  | calc {b} (op : Op) (a b' c : Code b) : Code b
  | up (a : Code false) : Code true
  | use {b} (a : Code false) (f : Code b) : Code b
  | save (a f : Code true) : Code true
  | build {b} (d : Nat) (count : Code false) (body : Code b) : Code b
  | map {b} (d : Nat) (a : Code false) (body : Code b) : Code b
  | fold {b} (d : Nat) (a : Code false) (z body : Code b) : Code b
  | dense (t body : Code false) : Code true

def Code.run (n k : Nat) (s : Val) : {b : Bool} → Code b → Val
  | _, .arg => s
  | _, .lit i => .num i
  | _, .bound d => .num ((n+2)^d)
  | _, .calc op x y z => act (x.run n k s) (y.run n k s) (z.run n k s) op
  | _, .up x => x.run n k s
  | _, .use x f => f.run n k (x.run n k s)
  | _, .save x f => f.run n k (.pair s (x.run n k s))
  | _, .build d count f =>
    let m := min (count.run n k s).n ((n+2)^d)
    .vec ((List.range m).map (fun i => f.run n k (.pair s (.num i))))
  | _, .map d a f =>
    .vec (((a.run n k s).v.take ((n+2)^d)).map (fun v => f.run n k (.pair s v)))
  | _, .fold d a z f =>
    let l := (a.run n k s).v.take ((n+2)^d)
    l.foldr (fun i v => f.run n k (.pair s (.pair i v))) (z.run n k s)
  | _, .dense t f =>
    let m := min (t.run n k s).n k
    .vec ((masks (layout m)).map (fun u => f.run n k (.pair s (put u))))

end DualColoring.Uniform.Bounded
