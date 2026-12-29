import DualColoring.BoundedHeapMask
import DualColoring.BoundedHeapEval
import DualColoring.BoundedSteps

/-!
# Transition function for the word machine

The caller supplies two dimension words. The only dynamic storage is a
word-addressed heap and a stack of statically bounded depth. Code and
exponents are static control labels. Each cap is unrolled at that label.
A vector is reserved once, then initialized from right to left.
-/

namespace DualColoring.Uniform.Bounded.VM
open Machine (Op Val put)
open Heap

inductive Feed (w : Nat) where
  | indices
  | data (x : Handle w)
  | reduce (x : Handle w)
  | bits (t : Word w)

inductive Frame (w : Nat) where
  | first {b} (o : Op) (y z : Code b) (s : Handle w)
  | second {b} (o : Op) (x : Handle w) (z : Code b) (s : Handle w)
  | third (o : Op) (x y : Handle w)
  | applyTo {b} (f : Code b)
  | saveIn (f : Code true) (s : Handle w)
  | start {b} (byIndex : Bool) (d : Nat) (f : Code b) (s : Handle w)
  | seedOf {b} (d : Nat) (z f : Code b) (s : Handle w)
  | seeded {b} (d : Nat) (a : Handle w) (f : Code b) (s : Handle w)
  | dense (f : Code false) (s : Handle w)
  | decoded {b} (t i : Word w) (f : Code b) (s v : Handle w)
  | resume {b} (a : Feed w) (f : Code b) (s : Handle w) (i : Word w) (v : Handle w)

abbrev Stack (w : Nat) := List (Frame w)

inductive State (w : Nat) where
  | enter {b} (S : Store w) (c : Code b) (s : Handle w) (r : Stack w)
  | ret (S : Store w) (v : Handle w) (r : Stack w)
  | loop {b} (S : Store w) (a : Feed w) (f : Code b) (s : Handle w)
      (i : Word w) (v : Handle w) (r : Stack w)
  | decode (S : Store w) (x : Decoder w) (r : Stack w)

variable {w : Nat}

def least (x y : Word w) : Word w := if x ≤ y then x else y

@[simp] theorem least_val (x y : Word w) : (least x y).val = min x.val y.val := by
  simp only [least, Fin.le_def, Nat.min_def]
  split <;> rfl

def next (n k : Word w) : State w → State w
  | .enter S .arg s r => .ret S s r
  | .enter S (.lit i) _ r => .ret S (.num (Word.ofNat w i)) r
  | .enter S (.bound d) _ r => .ret S (.num (Word.cap n d)) r
  | .enter S (.calc o x y z) s r => .enter S x s (.first o y z s :: r)
  | .enter S (.up c) s r => .enter S c s r
  | .enter S (.use x f) s r => .enter S x s (.applyTo f :: r)
  | .enter S (.save x f) s r => .enter S x s (.saveIn f s :: r)
  | .enter S (.build d a f) s r => .enter S a s (.start true d f s :: r)
  | .enter S (.map d a f) s r => .enter S a s (.start false d f s :: r)
  | .enter S (.fold d a z f) s r => .enter S a s (.seedOf d z f s :: r)
  | .enter S (.dense t f) s r => .enter S t s (.dense f s :: r)
  | .ret S v [] => .ret S v []
  | .ret S x (.first o y z s :: r) => .enter S y s (.second o x z s :: r)
  | .ret S y (.second o x z s :: r) => .enter S z s (.third o x y :: r)
  | .ret S z (.third o x y :: r) =>
    let p := eval S x y z o
    .ret p.1 p.2 r
  | .ret S v (.applyTo f :: r) => .enter S f v r
  | .ret S v (.saveIn f s :: r) =>
    let p := mkPair S s v
    .enter p.1 f p.2 r
  | .ret S v (.start b d f s :: r) =>
    let m := least (if b then v.n else v.len) (Word.cap n d)
    let p := reserve S m
    .loop p.1 (if b then .indices else .data v) f s m p.2 r
  | .ret S a (.seedOf d z f s :: r) => .enter S z s (.seeded d a f s :: r)
  | .ret S v (.seeded d a f s :: r) =>
    .loop S (.reduce a) f s (least a.len (Word.cap n d)) v r
  | .ret S t (.dense f s :: r) =>
    let u := least t.n k
    let m := Word.satPow u
    let p := reserve S m
    .loop p.1 (.bits u) f s m p.2 r
  | .ret S y (.decoded t i f s v :: r) =>
    let p := mkPair S s y
    .enter p.1 f p.2 (.resume (.bits t) f s i v :: r)
  | .ret S y (.resume a f s i v :: r) =>
    match a with
    | .reduce _ => .loop S a f s i y r
    | _ =>
      let p := prepend S v y
      .loop p.1 a f s i p.2 r
  | .loop S a f s m v r =>
    if m = 0 then .ret S v r else
    let i := Word.minus m (Word.ofNat w 1)
    let tail := Frame.resume a f s i v :: r
    match a with
    | .indices =>
      let p := mkPair S s (.num i)
      .enter p.1 f p.2 tail
    | .data x =>
      let p := mkPair S s (get S x i (zero w))
      .enter p.1 f p.2 tail
    | .reduce x =>
      let q := mkPair S (get S x i (zero w)) v
      let p := mkPair q.1 s q.2
      .enter p.1 f p.2 tail
    | .bits t =>
      let p := beginDecode S t i
      .decode p.1 p.2 (.decoded t i f s v :: r)
  | .decode S x r =>
    match decodeStep S x with
    | .inl (T,y) => .decode T y r
    | .inr (T,y) => .ret T y r

def execute (n k : Word w) : Nat → State w → State w
  | 0, s => s
  | j+1, s => execute n k j (next n k s)

end DualColoring.Uniform.Bounded.VM
