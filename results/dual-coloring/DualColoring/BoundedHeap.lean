import DualColoring.MachineCore
import DualColoring.BoundedALU

/-!
# A finite, word-addressed store

A handle occupies a tag and at most two words. A pair points to two
consecutive handles. A vector points to its first element and carries
its length. A private builder reserves its entire segment in one step
and fills it backwards. Its unfilled prefix is never read.

There are no lists or recursive values in a cell. Lists occur only in the
representation predicate and its proofs. Addresses count fixed-size cells.
-/

namespace DualColoring.Uniform.Bounded.Heap
open Machine

inductive Handle (w : Nat) where
  | num (x : Word w)
  | pair (base : Word w)
  | vec (base len : Word w)

structure Store (w : Nat) where
  top : Word w
  mem : Word w → Option (Handle w)

variable {w : Nat}

def wrap (w n : Nat) : Word w :=
  ⟨n % 2^w, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem wrap_val {n : Nat} (hn : n < 2^w) : (wrap w n).val = n :=
  Nat.mod_eq_of_lt hn

@[simp] theorem wrap_self (x : Word w) : wrap w x.val = x := Fin.ext (wrap_val x.isLt)
@[simp] theorem wrap_zero (w : Nat) : (wrap w 0).val = 0 := Nat.zero_mod _

def zero (w : Nat) : Handle w := .num 0
def empty (w : Nat) : Handle w := .vec 0 0
def reset (w : Nat) : Store w := ⟨0, fun _ => none⟩

def read (S : Store w) (p : Word w) : Handle w := (S.mem p).getD (zero w)
def write (S : Store w) (p : Word w) (x : Handle w) : Store w :=
  { S with mem := fun i => if i = p then some x else S.mem i }

theorem read_some {S : Store w} {p : Word w} {x : Handle w}
    (h : S.mem p = some x) : read S p = x := by rw [read,h]; rfl

@[simp] theorem write_at (S : Store w) (p : Word w) (x : Handle w) :
    (write S p x).mem p = some x := by simp [write]
theorem write_off (S : Store w) {p i : Word w} (x : Handle w) (h : i ≠ p) :
    (write S p x).mem i = S.mem i := if_neg h

/-- Old readable cells are protected, including those of a partially
filled vector. Filling an unused slot is allowed. -/
structure Extends (S T : Store w) : Prop where
  mono : S.top.val ≤ T.top.val
  keeps : ∀ (p : Word w) x, p.val < S.top.val → S.mem p = some x → T.mem p = some x

/-- A complete subcomputation may change only cells at and above its
initial bump pointer. Cells reserved by a caller remain untouched. -/
structure Growth (S T : Store w) : Prop where
  mono : S.top.val ≤ T.top.val
  keeps : ∀ p : Word w, p.val < S.top.val → T.mem p = S.mem p

variable {S T U : Store w}
theorem Extends.refl (S : Store w) : Extends S S :=
  ⟨Nat.le_refl _, fun _ _ _ h => h⟩
theorem Extends.trans (a : Extends S T) (b : Extends T U) : Extends S U :=
  ⟨Nat.le_trans a.mono b.mono, fun i x h e =>
    b.keeps i x (Nat.lt_of_lt_of_le h a.mono) (a.keeps i x h e)⟩
theorem Growth.refl (S : Store w) : Growth S S :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩
theorem Growth.trans (a : Growth S T) (b : Growth T U) : Growth S U :=
  ⟨Nat.le_trans a.mono b.mono, fun i h =>
    (b.keeps i (Nat.lt_of_lt_of_le h a.mono)).trans (a.keeps i h)⟩
theorem Growth.extends_ (a : Growth S T) : Extends S T :=
  ⟨a.mono, fun i _ h e => (a.keeps i h).trans e⟩

/-- A logical description of the finite graph stored at a handle.
Only initialized locations below the bump pointer can be reached. -/
inductive Rep (S : Store w) : Handle w → Val → Prop where
  | num (x : Word w) : Rep S (.num x) (.num x.val)
  | pair {p : Word w} {x y : Handle w} {u v : Val}
      (bound : p.val + 2 ≤ S.top.val)
      (left : S.mem p = some x)
      (right : S.mem (wrap w (p.val+1)) = some y)
      (first : Rep S x u) (second : Rep S y v) :
      Rep S (.pair p) (.pair u v)
  | vec {p len : Word w} {vs : List Val}
      (size : len.val = vs.length)
      (bound : p.val + len.val ≤ S.top.val)
      (init : ∀ i : Nat, i < vs.length → S.mem (wrap w (p.val+i)) ≠ none)
      (items : ∀ (i : Nat) (hi : i < vs.length),
        Rep S (read S (wrap w (p.val+i))) vs[i]) :
      Rep S (.vec p len) (.vec vs)

variable {x y : Handle w} {u v : Val}

theorem Rep.weaken (h : Rep S x u) (le : Extends S T) : Rep T x u := by
  induction h with
  | num => exact .num _
  | @pair p x y u v bound left right _ _ ih jh =>
    exact .pair (Nat.le_trans bound le.mono)
      (le.keeps _ _ (by omega) left)
      (le.keeps _ _ (by rw [wrap_val (by omega)]; omega) right) ih jh
  | @vec p l vs size bound init _ ih =>
    have keep (i : Nat) (hi : i < vs.length) :
        T.mem (wrap w (p.val+i)) = S.mem (wrap w (p.val+i)) := by
      cases h : S.mem (wrap w (p.val+i)) with
      | none => exact False.elim (init i hi h)
      | some x => exact le.keeps _ _ (by rw [wrap_val (by omega)]; omega) h
    refine .vec size (Nat.le_trans bound le.mono)
      (fun i hi => by rw [keep i hi]; exact init i hi) ?_
    intro i hi
    rw [read,keep i hi]
    exact ih i hi

def Fresh (S : Store w) : Prop :=
  ∀ p : Word w, S.top.val ≤ p.val → S.mem p = none

theorem reset_fresh (w : Nat) : Fresh (reset w) := fun _ _ => rfl

theorem Rep.zero (S : Store w) : Rep S (Heap.zero w) (.num 0) := .num _
theorem Rep.empty (S : Store w) : Rep S (Heap.empty w) (.vec []) :=
  .vec rfl (Nat.zero_le _) (by simp) (by simp)

def Handle.n : Handle w → Word w | .num z => z | _ => 0
def Handle.len : Handle w → Word w | .vec _ n => n | _ => 0
def Handle.base : Handle w → Word w | .vec p _ | .pair p => p | _ => 0

theorem Rep.n (h : Rep S x u) : x.n.val = u.n := by cases h <;> rfl
theorem Rep.len (h : Rep S x u) : x.len.val = u.v.length := by
  cases h with
  | vec size => exact size
  | _ => rfl

def fst (S : Store w) : Handle w → Handle w
  | .pair p => read S p
  | _ => zero w

def snd (S : Store w) : Handle w → Handle w
  | .pair p => read S (wrap w (p.val+1))
  | _ => zero w

def get (S : Store w) (x : Handle w) (i : Word w) (d : Handle w) : Handle w :=
  if i < x.len then read S (x.base + i) else d

theorem Rep.fst (h : Rep S x u) : Rep S (Heap.fst S x) u.l := by
  cases h with
  | pair _ left _ first _ => rw [Heap.fst,read_some left]; exact first
  | _ => exact .zero _

theorem Rep.snd (h : Rep S x u) : Rep S (Heap.snd S x) u.r := by
  cases h with
  | pair _ _ right _ second => rw [Heap.snd,read_some right]; exact second
  | _ => exact .zero _

theorem Rep.get (h : Rep S x u) (i : Word w) (d : Rep S y v) :
    Rep S (Heap.get S x i y) (u.v[i.val]?.getD v) := by
  simp only [Heap.get, Fin.lt_def, h.len]
  split
  next hi =>
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    cases h with
    | vec _ _ _ items => exact items _ hi
    | _ => simp [Val.v] at hi
  next hi =>
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    exact d

def mkPair (S : Store w) (x y : Handle w) : Store w × Handle w :=
  ({ write (write S S.top x) (wrap w (S.top.val+1)) y with
      top := wrap w (S.top.val+2) }, .pair S.top)

structure Alloc (S T : Store w) (slots : Nat) : Prop extends Growth S T where
  top_eq : T.top.val = S.top.val + slots
  fresh : Fresh S → Fresh T

theorem word_ne {p q : Word w} (h : p.val ≠ q.val) : p ≠ q := fun he => h (congrArg Fin.val he)

theorem mkPair_spec (hx : Rep S x u) (hy : Rep S y v)
    (room : S.top.val+2 < 2^w) :
    Alloc S (mkPair S x y).1 2 ∧ Rep (mkPair S x y).1 (mkPair S x y).2 (.pair u v) := by
  let p := wrap w (S.top.val+1)
  have hp : p.val = S.top.val+1 := wrap_val (by omega)
  let T := (mkPair S x y).1
  change Alloc S T 2 ∧ Rep T (.pair S.top) (.pair u v)
  have ht : T.top.val = S.top.val+2 := wrap_val room
  have keep (i : Word w) (ha : i ≠ S.top) (hb : i ≠ p) : T.mem i = S.mem i :=
    (write_off (write S S.top x) y hb).trans (write_off S x ha)
  have gr : Growth S T := ⟨by omega, fun i h => keep i (word_ne (by omega)) (word_ne (by omega))⟩
  refine ⟨⟨gr, ht, fun fresh i hi => (keep i (word_ne (by omega)) (word_ne (by omega))).trans
    (fresh i (by omega))⟩, ?_⟩
  exact .pair (Nat.le_of_eq ht.symm)
    ((write_off (write S S.top x) (i := S.top) (p := p) y (word_ne (by omega))).trans
      (write_at _ _ _))
    (write_at _ _ _) (hx.weaken gr.extends_) (hy.weaken gr.extends_)

/-- A private reverse-filled vector. The left endpoint and remaining
capacity are ghost parameters. The handle stores only the beginning
and length of the currently initialized suffix. -/
structure Buffer (S : Store w) (h : Handle w) (vs : List Val)
    (start r : Nat) : Prop where
  rep : Rep S h (.vec vs)
  pos : h.base.val = start + r
  free : ∀ i : Word w, start ≤ i.val → i.val < h.base.val → S.mem i = none

variable {vs : List Val} {start r : Nat}

theorem Rep.bound_vec (h : Rep S x (.vec vs)) :
    x.base.val + x.len.val ≤ S.top.val := by
  cases h with | vec _ bound => exact bound

theorem Buffer.weaken (h : Buffer S x vs start r) (g : Growth S T) :
    Buffer T x vs start r :=
  ⟨h.rep.weaken g.extends_,h.pos,fun i hlo hhi =>
    (g.keeps i (by have := h.rep.bound_vec; omega)).trans (h.free i hlo hhi)⟩

def reserve (S : Store w) (count : Word w) : Store w × Handle w :=
  let q := S.top+count
  ({ S with top := q }, .vec q 0)

theorem reserve_spec (hs : Fresh S) (count : Word w) (room : S.top.val+count.val < 2^w) :
    Alloc S (reserve S count).1 count.val ∧
    Buffer (reserve S count).1 (reserve S count).2 [] S.top.val count.val := by
  have ht : (S.top+count).val = S.top.val + count.val := wrap_val room
  have ht' : (reserve S count).1.top.val = S.top.val + count.val := ht
  refine ⟨⟨⟨by omega, fun _ _ => rfl⟩, ht', fun fresh i hi => fresh i (by omega)⟩,
    ⟨?_, ht, fun i hlo _ => hs i hlo⟩⟩
  exact .vec rfl (Nat.le_refl _) (by simp) (by simp)

def prepend (S : Store w) (h x : Handle w) : Store w × Handle w :=
  let q := wrap w (h.base.val-1)
  (write S q x, .vec q (wrap w (h.len.val+1)))

structure Fill (S T : Store w) (start : Nat) : Prop extends Extends S T where
  top_eq : T.top = S.top
  fresh : Fresh S → Fresh T
  below : ∀ i : Word w, i.val < start → T.mem i = S.mem i

theorem Fill.growth (f : Fill S T start) (g : Growth U S) (hs : U.top.val ≤ start) :
    Growth U T :=
  ⟨Nat.le_trans g.mono f.mono, fun i hi =>
    (f.below i (Nat.lt_of_lt_of_le hi hs)).trans (g.keeps i hi)⟩

private theorem prepend_rep {p len : Word w}
    (h : Rep S (.vec p len) (.vec vs)) (hx : Rep S x u)
    (pos : 0 < p.val) (e : Extends S (prepend S (.vec p len) x).1) :
    Rep (prepend S (.vec p len) x).1 (prepend S (.vec p len) x).2 (.vec (u::vs)) := by
  let q := wrap w (p.val-1)
  have hq : q.val = p.val-1 := wrap_val (by omega)
  let T := write S q x
  have hx' := hx.weaken e
  have h' : Rep T (.vec p len) (.vec vs) := h.weaken e
  cases h' with
  | vec size bound init items =>
    have hl : (wrap w (len.val+1)).val = len.val+1 := wrap_val (by omega)
    have eqi (i : Nat) : q.val+(i+1) = p.val+i := by omega
    change Rep T (.vec q (wrap w (len.val+1))) (.vec (u::vs))
    refine .vec (by rw [hl,size,List.length_cons]) (by omega) ?_ ?_
    · intro i hi
      cases i with
      | zero => rw [Nat.add_zero,wrap_self,show T.mem q = some x from write_at S q x]; simp
      | succ i =>
        rw [eqi]
        exact init i (by simpa using hi)
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero,wrap_self, read_some (show T.mem q = some x from write_at S q x)]
        exact hx'
      | succ i =>
        rw [eqi]
        exact items i (by simpa using hi)

theorem prepend_spec (h : Buffer S y vs start (r+1)) (hx : Rep S x u) :
    Fill S (prepend S y x).1 start ∧
    Buffer (prepend S y x).1 (prepend S y x).2 (u::vs) start r := by
  let q := wrap w (y.base.val-1)
  have hpos := h.pos
  have hbd := h.rep.bound_vec
  have hq : q.val = y.base.val-1 := wrap_val (by omega)
  have hfree := h.free q (by omega) (by omega)
  have e : Extends S (write S q x) := by
    refine ⟨Nat.le_refl _, fun i z _ hiz => ?_⟩
    have hne : i ≠ q := by
      intro eq
      subst i
      rw [hfree] at hiz
      contradiction
    exact (write_off _ x hne).trans hiz
  have rep : Rep (prepend S y x).1 (prepend S y x).2 (.vec (u::vs)) := by
    have hy := h.rep
    have hp : 0 < y.base.val := by omega
    clear h hpos hbd hq hfree
    unfold q at e
    cases hy
    exact prepend_rep (by constructor <;> assumption) hx hp e
  change Fill S (write S q x) start ∧ Buffer (write S q x)
    (.vec q (wrap w (y.len.val+1))) (u::vs) start r
  refine ⟨⟨e,rfl,?_,fun i hi => write_off S x (word_ne (by omega))⟩,
    ⟨rep,show q.val = start+r by omega,?_⟩⟩
  · intro hf i hi
    change S.top.val ≤ i.val at hi
    exact (write_off S x (p := q) (i := i) (word_ne (by omega))).trans (hf i hi)
  · intro i hlo hhi
    change i.val < q.val at hhi
    exact (write_off S x (p := q) (i := i) (word_ne (by omega))).trans
      (h.free i hlo (by omega))

end DualColoring.Uniform.Bounded.Heap
