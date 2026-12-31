import DualColoring.BoundedHeapLayout
import DualColoring.BoundedVM

/-!
# Execution on scalar memory

The concrete transition uses a scalar memory, with the allocation
frontier in a separate register. Its only memory primitives are
`Raw.load` and `Raw.save`. A reduction reads one element and allocates
two pairs, incurring three scalar reads and twelve scalar writes.
All other cases read and write at most as many words.

The abstraction functions below are used only in proofs. The concrete
machine never converts a memory into a heap or serializes a new heap
during a transition.
-/
namespace DualColoring.Uniform.Bounded.VM.Scalar
open Machine (Op)
open Heap (Handle Raw Decoder wrap zero)

structure Memory (w : Nat) where
  raw : Raw w
  top : Word w

variable {w : Nat}

def Memory.view (S : Memory w) := Raw.view S.raw S.top

def mkPair (S : Memory w) (x y : Handle w) : Memory w × Handle w :=
  let M := Raw.save S.raw S.top x
  let M' := Raw.save M (wrap w (S.top.val+1)) y
  (⟨M',wrap w (S.top.val+2)⟩,.pair S.top)

def reserve (S : Memory w) (count : Word w) : Memory w × Handle w :=
  let p := S.top + count
  (⟨S.raw,p⟩,.vec p 0)

def prepend (S : Memory w) (h x : Handle w) : Memory w × Handle w :=
  let p := wrap w (h.base.val-1)
  (⟨Raw.save S.raw p x,S.top⟩,.vec p (wrap w (h.len.val+1)))

def read (S : Memory w) (p : Word w) : Handle w :=
  (Raw.load S.raw p).getD (zero w)

def get (S : Memory w) (x : Handle w) (i : Word w) (d : Handle w) : Handle w :=
  if i < x.len then read S (x.base+i) else d

/-- The remaining scalar operations do not access the heap, so no
memory is passed to them. -/
def eval (S : Memory w) (x y z : Handle w) : Op → Memory w × Handle w
  | .pair => mkPair S x y
  | .fst => (S, match x with
      | .pair p => read S p
      | _ => zero w)
  | .snd => (S, match x with
      | .pair p => read S (wrap w (p.val+1))
      | _ => zero w)
  | .get => (S, get S x y.n z)
  | op => (S, (Heap.eval (Heap.reset w) x y z op).2)

def beginDecode (S : Memory w) (t i : Word w) : Memory w × Decoder w :=
  let z := reserve S t
  (z.1, ⟨t,i,0,z.2⟩)

def decodeStep (S : Memory w) (x : Decoder w) :
    (Memory w × Decoder w) ⊕ (Memory w × Handle w) :=
  if x.j < x.t then
    let k := x.j + 1
    if Word.rem x.i (Word.satPow k) < Word.satPow x.j then
      .inl (S, ⟨x.t, x.i, k, x.buf⟩)
    else
      let z := prepend S x.buf (.num x.j)
      .inl (z.1, ⟨x.t, x.i, k, z.2⟩)
  else .inr (S, x.buf)

def out {α : Type} (p : Memory w × α) : Heap.Store w × α := (p.1.view,p.2)

theorem mkPair_view (S : Memory w) (x y : Handle w) :
    Heap.mkPair S.view x y = out (mkPair S x y) :=
  Raw.mkPair_view S.raw S.top x y

theorem reserve_view (S : Memory w) (count : Word w) :
    Heap.reserve S.view count = out (reserve S count) := rfl

theorem prepend_view (S : Memory w) (h x : Handle w) :
    Heap.prepend S.view h x = out (prepend S h x) :=
  Raw.prepend_view S.raw S.top h x

theorem get_view (S : Memory w) (x : Handle w) (i : Word w) (d : Handle w) :
    Heap.get S.view x i d = get S x i d := rfl

theorem eval_view (S : Memory w) (x y z : Handle w) (op : Op) :
    Heap.eval S.view x y z op = out (eval S x y z op) := by
  cases op with
  | pair => exact mkPair_view _ _ _
  | fst | snd => cases x <;> rfl
  | _ => rfl

theorem beginDecode_view (S : Memory w) (t i : Word w) :
    Heap.beginDecode S.view t i = out (beginDecode S t i) := rfl

theorem decodeStep_view (S : Memory w) (x : Decoder w) :
    Heap.decodeStep S.view x = Sum.map out out (decodeStep S x) := by
  unfold Heap.decodeStep decodeStep
  split
  · dsimp only
    split
    · rfl
    · rw [prepend_view]; rfl
  · rfl

inductive State (w : Nat) where
  | enter {b} (S : Memory w) (c : Code b) (s : Handle w) (r : Stack w)
  | ret (S : Memory w) (v : Handle w) (r : Stack w)
  | loop {b} (S : Memory w) (a : Feed w) (f : Code b) (s : Handle w)
      (i : Word w) (v : Handle w) (r : Stack w)
  | decode (S : Memory w) (x : Decoder w) (r : Stack w)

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

def State.view : State w → VM.State w
  | .enter S c h r => .enter S.view c h r
  | .ret S h r => .ret S.view h r
  | .loop S a f h i v r => .loop S.view a f h i v r
  | .decode S x r => .decode S.view x r

theorem next_view (n k : Word w) (s : State w) :
    (next n k s).view = VM.next n k s.view := by
  cases s with
  | enter S c h r => cases c <;> rfl
  | ret S h r =>
    cases r with
    | nil => rfl
    | cons frame r =>
      cases frame with
      | third | saveIn | decoded =>
        simp only [next, State.view, VM.next, eval_view, mkPair_view, out]
      | resume a =>
        cases a <;> simp only [next, State.view, VM.next, prepend_view, out]
      | _ => rfl
  | loop S a f h i v r =>
    by_cases hi : i = 0 <;> cases a <;>
      simp only [next.eq_def, State.view, VM.next.eq_def, hi, ↓reduceIte, get_view,
        mkPair_view, out, beginDecode_view]
  | decode S x r =>
    simp only [next.eq_def,State.view,VM.next.eq_def,decodeStep_view]
    cases decodeStep S x <;> rfl

theorem execute_view (n k : Word w) (j : Nat) (s : State w) :
    (execute n k j s).view = VM.execute n k j s.view := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => rw [execute,ih,next_view,VM.execute]

/-- Canonical scalar input layout. Only the initial allocation prefix
needs nonzero memory, by `Heap.Raw.pack_fresh`. -/
def input (S : Heap.Store w) : Memory w := ⟨Raw.pack S,S.top⟩

@[simp] theorem input_view (S : Heap.Store w) : (input S).view = S := Raw.view_pack S

theorem execute_ret {n k : Word w} {j : Nat} {s : State w} {T : Heap.Store w}
    {y : Handle w} {r : Stack w}
    (h : VM.execute n k j s.view = .ret T y r) :
    ∃ M, execute n k j s = .ret M y r ∧ M.view = T := by
  rw [← execute_view] at h
  cases e : execute n k j s <;> rw [e,State.view] at h
  all_goals cases h
  exact ⟨_,rfl,rfl⟩

theorem run_ret {n k : Word w} {j : Nat} {S T : Heap.Store w} {x y : Handle w}
    {b : Bool} {c : Code b} {r : Stack w}
    (h : VM.execute n k j (.enter S c x r) = .ret T y r) :
    ∃ M, execute n k j (.enter (input S) c x r) = .ret M y r ∧ M.view = T := by
  apply execute_ret
  rw [State.view,input_view]
  exact h

end DualColoring.Uniform.Bounded.VM.Scalar
