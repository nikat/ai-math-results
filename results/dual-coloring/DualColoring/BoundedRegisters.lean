import DualColoring.BoundedEnd

/-!
# Fixed register bank

For a fixed program the control, stack and all data registers fit in a
fixed number of physical words. The raw data memory stays separate.
Two header words hold the allocation pointer and stack depth. Each
record occupies twenty words, including padding for absent operands.
There is one active record and one record per potential stack entry.

The first-order image uses this encoder and readback at each transition.
Code and operations are named by indices into the static ROM. All scans
of labels and frame slots are bounded by the size of that fixed ROM.
-/

namespace DualColoring.Uniform.Bounded.VM.Scalar
open Heap (Handle Raw wrap)
open Machine (Op)

variable {w : Nat} {b : Bool}

/-- The number of physical registers is independent of width and input. -/
def registerCount (c : Code true) := 2 + 20 * ((rom c).length + 1)

abbrev Bank (c : Code true) (w : Nat) := Fin (registerCount c) → Word (w+2)

namespace Registers

/-- Intermediate notation for the fields of one record. -/
structure Slot (w : Nat) where
  tag : Fin 16 := 0
  grade : Bool := false
  mode : Bool := false
  op : Word w := 0
  a : Word w := 0
  b : Word w := 0
  t : Word w := 0
  i : Word w := 0
  j : Word w := 0
  x : Handle w := Heap.zero w
  y : Handle w := Heap.zero w
  src : Feed w := .indices

abbrev Block (w : Nat) := Fin 20 → Word (w+2)

def narrow (x : Word (w+2)) : Word w := wrap w x.val

@[simp] theorem narrow_widen (x : Word w) : narrow (Raw.widen x) = x := Heap.wrap_self _

def tagHi (w : Nat) (t : Fin 16) : Word (w+2) := Raw.tag w ⟨t.val/4,by omega⟩
def tagLo (w : Nat) (t : Fin 16) : Word (w+2) := Raw.tag w ⟨t.val%4,by omega⟩
def getTag (a b : Word (w+2)) : Fin 16 := ⟨(4*a.val+b.val)%16,by omega⟩

@[simp] theorem tag_roundtrip (t : Fin 16) :
    getTag (tagHi w t) (tagLo w t) = t := by
  apply Fin.ext
  simp only [getTag, tagHi, tagLo, Raw.tag_val]
  omega

def flag (w : Nat) (b : Bool) : Word (w+2) := if b then Raw.tag w 1 else 0
def getFlag (x : Word (w+2)) : Bool := x.val != 0

@[simp] theorem flag_roundtrip (b : Bool) : getFlag (flag w b) = b := by
  cases b <;> simp [getFlag,flag,Raw.tag_val]

def sourceTag : Feed w → Word (w+2)
  | .indices => Raw.tag w 0
  | .data _ => Raw.tag w 1
  | .reduce _ => Raw.tag w 2
  | .bits _ => Raw.tag w 3

def sourcePayload : Feed w → Handle w
  | .indices => Heap.zero w
  | .data h | .reduce h => h
  | .bits t => .num t

def getSource (a : Word (w+2)) (h : Handle w) : Feed w :=
  match a.val with
  | 0 => .indices
  | 1 => .data h
  | 2 => .reduce h
  | _ => .bits h.n

@[simp] theorem source_roundtrip (x : Feed w) :
    getSource (sourceTag x) (sourcePayload x) = x := by
  cases x <;> rfl

def getHandle (c : Raw.Cell w) : Handle w :=
  (Raw.unpack c).getD (Heap.zero w)

@[simp] theorem handle_roundtrip (x : Handle w) :
    getHandle (Raw.encode (some x)) = x := by rw [getHandle,Raw.unpack_encode]; rfl

def block (s : Slot w) : Block w := fun j =>
  let x := Raw.encode (some s.x)
  let y := Raw.encode (some s.y)
  let z := Raw.encode (some (sourcePayload s.src))
  match j.val with
  | 0 => tagHi w s.tag
  | 1 => tagLo w s.tag
  | 2 => flag w s.grade
  | 3 => flag w s.mode
  | 4 => Raw.widen s.op
  | 5 => Raw.widen s.a
  | 6 => Raw.widen s.b
  | 7 => Raw.widen s.t
  | 8 => Raw.widen s.i
  | 9 => Raw.widen s.j
  | 10 => x.kind
  | 11 => x.a
  | 12 => x.b
  | 13 => y.kind
  | 14 => y.a
  | 15 => y.b
  | 16 => sourceTag s.src
  | 17 => z.kind
  | 18 => z.a
  | _ => z.b

def unBlock (r : Block w) : Slot w :=
  ⟨getTag (r 0) (r 1), getFlag (r 2), getFlag (r 3),
   narrow (r 4), narrow (r 5), narrow (r 6), narrow (r 7), narrow (r 8), narrow (r 9),
   getHandle ⟨r 10,r 11,r 12⟩, getHandle ⟨r 13,r 14,r 15⟩,
   getSource (r 16) (getHandle ⟨r 17,r 18,r 19⟩)⟩

@[simp] theorem block_roundtrip (s : Slot w) : unBlock (block s) = s := by
  change Slot.mk (getTag (tagHi w s.tag) (tagLo w s.tag))
    (getFlag (flag w s.grade)) (getFlag (flag w s.mode))
    (narrow (Raw.widen s.op)) (narrow (Raw.widen s.a)) (narrow (Raw.widen s.b))
    (narrow (Raw.widen s.t)) (narrow (Raw.widen s.i)) (narrow (Raw.widen s.j))
    (getHandle (Raw.encode (some s.x))) (getHandle (Raw.encode (some s.y)))
    (getSource (sourceTag s.src) (getHandle (Raw.encode (some (sourcePayload s.src))))) = s
  simp only [tag_roundtrip,flag_roundtrip,narrow_widen,handle_roundtrip,source_roundtrip]

variable {c : Code true}

deriving instance DecidableEq for Machine.Op
deriving instance DecidableEq for Code
deriving instance DecidableEq for Item

/-- Select the first representable label for an item. The range of
the search is the fixed ROM length, independent of the word width. -/
def label (c : Code true) (x : Item) : Word w :=
  let acceptable := fun i => decide ((rom c)[(wrap w i).val]? = some x)
  wrap w (((List.range (rom c).length).find? acceptable).getD 0)

def codeAt (c : Code true) (b : Bool) (p : Word w) : Code b :=
  match (rom c)[p.val]? with
  | some (.code (b := d) f) => if h : d = b then h ▸ f else .arg
  | _ => .arg

def opAt (c : Code true) (p : Word w) : Op :=
  match (rom c)[p.val]? with
  | some (.op o) => o
  | _ => .plus

def Available (c : Code true) (w : Nat) (x : Item) : Prop :=
  x.value < 2^w ∧ ∃ i : Word w, (rom c)[i.val]? = some x

def Covered (c : Code true) (w : Nat) (xs : List Item) : Prop :=
  ∀ x ∈ xs, Available c w x

theorem covered_cons (x : Item) (xs : List Item) :
    Covered c w (x::xs) ↔ Available c w x ∧ Covered c w xs := by simp [Covered]

theorem covered_append (xs ys : List Item) :
    Covered c w (xs++ys) ↔ Covered c w xs ∧ Covered c w ys := by
  simp [Covered, or_imp, forall_and]

theorem Available.get {x : Item} (h : Available c w x) :
    (rom c)[(label c x : Word w).val]? = some x := by
  let p := fun i => decide ((rom c)[(wrap w i).val]? = some x)
  change (rom c)[(wrap w (((List.range (rom c).length).find? p).getD 0)).val]? = some x
  cases e : (List.range (rom c).length).find? p with
  | none =>
    obtain ⟨i,hi⟩ := h.2
    have mem := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).choose
    have bad := List.find?_eq_none.mp e i.val mem
    exact False.elim (bad (by simp [p,hi]))
  | some i =>
    have yes := List.find?_some e
    change (rom c)[(wrap w i).val]? = some x
    exact of_decide_eq_true yes

theorem Covered.code {f : Code b} (h : Covered c w (rom f)) :
    codeAt c b (label c (.code f) : Word w) = f := by
  simp [codeAt,(h _ (rom_self f)).get]

theorem Available.op {o : Op} (h : Available c w (.op o)) :
    opAt c (label c (.op o) : Word w) = o := by simp [opAt,h.get]

theorem Available.exp {d : Nat} (h : Available c w (.exponent d)) :
    (wrap w d).val = d := Heap.wrap_val h.1

def encodeFrame (c : Code true) : Frame w → Slot w
  | @Frame.first _ b o f g x =>
    { tag := 0, grade := b, op := label c (.op o), a := label c (.code f),
      b := label c (.code g), x := x }
  | @Frame.second _ b o x f y =>
    { tag := 1, grade := b, op := label c (.op o), a := label c (.code f), x := x, y := y }
  | .third o x y => { tag := 2, op := label c (.op o), x := x, y := y }
  | @Frame.applyTo _ b f => { tag := 3, grade := b, a := label c (.code f) }
  | .saveIn f x => { tag := 4, a := label c (.code f), x := x }
  | @Frame.start _ b mode d f x =>
    { tag := 5, grade := b, mode := mode, t := wrap w d, a := label c (.code f), x := x }
  | @Frame.seedOf _ b d f g x =>
    { tag := 6, grade := b, t := wrap w d, a := label c (.code f),
      b := label c (.code g), x := x }
  | @Frame.seeded _ b d x f y =>
    { tag := 7, grade := b, t := wrap w d, a := label c (.code f), x := x, y := y }
  | .dense f x => { tag := 8, a := label c (.code f), x := x }
  | @Frame.decoded _ b t i f x y =>
    { tag := 9, grade := b, t := t, i := i, a := label c (.code f), x := x, y := y }
  | @Frame.resume _ b a f x i y =>
    { tag := 10, grade := b, src := a, i := i, a := label c (.code f), x := x, y := y }

def readFrame (c : Code true) (s : Slot w) : Frame w :=
  match s.tag.val with
  | 0 => .first (opAt c s.op) (codeAt c s.grade s.a) (codeAt c s.grade s.b) s.x
  | 1 => .second (opAt c s.op) s.x (codeAt c s.grade s.a) s.y
  | 2 => .third (opAt c s.op) s.x s.y
  | 3 => .applyTo (codeAt c s.grade s.a)
  | 4 => .saveIn (codeAt c true s.a) s.x
  | 5 => .start s.mode s.t.val (codeAt c s.grade s.a) s.x
  | 6 => .seedOf s.t.val (codeAt c s.grade s.a) (codeAt c s.grade s.b) s.x
  | 7 => .seeded s.t.val s.x (codeAt c s.grade s.a) s.y
  | 8 => .dense (codeAt c false s.a) s.x
  | 9 => .decoded s.t s.i (codeAt c s.grade s.a) s.x s.y
  | _ => .resume s.src (codeAt c s.grade s.a) s.x s.i s.y

theorem frame_roundtrip (f : Frame w) (h : Covered c w f.items) :
    readFrame c (encodeFrame c f) = f := by
  cases f <;> simp only [Frame.items, covered_cons, covered_append] at h
  case first => simp [encodeFrame,readFrame,h.1.op,h.2.1.code,h.2.2.code]
  case second => simp [encodeFrame,readFrame,h.1.op,h.2.code]
  case third => simp [encodeFrame,readFrame,h.1.op]
  case start => simp [encodeFrame,readFrame,h.1.exp,h.2.code] <;> rfl
  case seedOf => simp [encodeFrame,readFrame,h.1.exp,h.2.1.code,h.2.2.code] <;> rfl
  case seeded => simp [encodeFrame,readFrame,h.1.exp,h.2.code] <;> rfl
  all_goals simp [encodeFrame,readFrame,h.code] <;> rfl

def top : State w → Word w
  | .enter m .. | .ret m .. | .loop m .. | .decode m .. => m.top

def encodeActive (c : Code true) : State w → Slot w
  | @State.enter _ b _ f x _ =>
    { tag := 0, grade := b, a := label c (.code f), x := x }
  | .ret _ x _ => { tag := 1, x := x }
  | @State.loop _ b _ a f x i y _ =>
    { tag := 2, grade := b, src := a, a := label c (.code f), x := x, i := i, y := y }
  | .decode _ d _ => { tag := 3, t := d.t, i := d.i, j := d.j, x := d.buf }

def readActive (c : Code true) (s : Slot w) (m : Memory w) (r : Stack w) : State w :=
  match s.tag.val with
  | 0 => .enter m (codeAt c s.grade s.a) s.x r
  | 1 => .ret m s.x r
  | 2 => .loop m s.src (codeAt c s.grade s.a) s.x s.i s.y r
  | _ => .decode m ⟨s.t,s.i,s.j,s.x⟩ r

theorem active_roundtrip (u : State w) (h : Covered c w u.view.items) :
    readActive c (encodeActive c u) ⟨u.raw,top u⟩ u.view.frames = u := by
  cases u with
  | enter | loop =>
    simp only [State.view, VM.State.items, covered_append] at h
    simp [encodeActive, readActive, top, State.raw, State.view, VM.State.frames, h.1.code]
  | _ => rfl

theorem stack_covered (u : State w) (h : Covered c w u.view.items) :
    Covered c w (u.view.frames.flatMap Frame.items) := by
  cases u with
  | enter | loop =>
    simp only [State.view, VM.State.items, covered_append] at h
    exact h.2
  | _ => exact h

def record (c : Code true) (u : State w) : Nat → Slot w
  | 0 => encodeActive c u
  | i+1 => match u.view.frames[i]? with
    | some f => encodeFrame c f
    | none => {}

def encode (c : Code true) (u : State w) : Bank c w := fun k =>
  if k.val = 0 then Raw.widen (top u)
  else if k.val = 1 then Raw.widen (wrap w u.view.frames.length)
  else block (record c u ((k.val-2)/20)) ⟨(k.val-2)%20,by omega⟩

def getTop (r : Bank c w) : Word w :=
  narrow (r ⟨0,by unfold registerCount; omega⟩)

def depth (r : Bank c w) : Nat :=
  min (narrow (r ⟨1,by unfold registerCount; omega⟩)).val (rom c).length

def readRecord (r : Bank c w) (j : Nat) : Slot w :=
  if h : j ≤ (rom c).length then
    unBlock (fun i => r ⟨2 + 20*j + i.val,by unfold registerCount; omega⟩)
  else {}

theorem record_roundtrip (u : State w) (j : Nat) (hj : j ≤ (rom c).length) :
    readRecord (encode c u) j = record c u j := by
  rw [readRecord,dif_pos hj]
  refine Eq.trans (congrArg unBlock ?_) (block_roundtrip _)
  funext i
  have hd : (2+20*j+i.val-2)/20 = j := by omega
  have hm : (⟨(2+20*j+i.val-2)%20,by omega⟩ : Fin 20) = i := Fin.ext (by change (2+20*j+i.val-2)%20 = i.val; omega)
  simp only [encode,if_neg (by omega : 2+20*j+i.val ≠ 0),
    if_neg (by omega : 2+20*j+i.val ≠ 1),hd,hm]

theorem getTop_encode (c : Code true) (u : State w) :
    getTop (encode c u) = top u := by
  simp only [getTop,encode,if_true,narrow_widen]

theorem depth_encode {u : State w} (h : ControlOK c u) :
    depth (encode c u) = u.view.frames.length := by
  change min (narrow (Raw.widen (wrap w u.view.frames.length))).val (rom c).length = _
  rw [narrow_widen,Heap.wrap_val (Nat.lt_of_le_of_lt h.1 h.2.1),Nat.min_eq_left h.1]

def readStack (r : Bank c w) : Stack w :=
  (List.range (depth r)).map (fun i => readFrame c (readRecord r (i+1)))

theorem stack_roundtrip {u : State w} (h : ControlOK c u) :
    readStack (encode c u) = u.view.frames := by
  rw [readStack, depth_encode h]
  apply List.ext_getElem
  · simp
  intro i _ hi
  have le := Nat.le_trans (Nat.succ_le_of_lt hi) h.1
  rw [List.getElem_map,List.getElem_range,record_roundtrip _ _ le,
    record,List.getElem?_eq_getElem hi]
  apply frame_roundtrip
  intro a ha
  exact stack_covered u h.2.2 a
    (List.mem_flatMap.mpr ⟨_,List.getElem_mem hi,ha⟩)

end Registers

/-- Readback takes a bank of physical words and the data memory.
Every lookup is into one of these arrays or the fixed program ROM. -/
def readBank (c : Code true) (M : Raw w) (r : Bank c w) : State w :=
  Registers.readActive c (Registers.readRecord r 0) ⟨M,Registers.getTop r⟩
    (Registers.readStack r)

theorem readBank_encode {c : Code true} {u : State w} (h : ControlOK c u) :
    readBank c u.raw (Registers.encode c u) = u := by
  rw [readBank,Registers.record_roundtrip _ _ (Nat.zero_le _),Registers.record,
    Registers.getTop_encode,Registers.stack_roundtrip h]
  exact Registers.active_roundtrip u h.2.2

/-- A fixed number of registers suffices for every well-controlled state,
regardless of the width of physical memory or the number of elapsed steps. -/
theorem bank_exists {c : Code true} {u : State w} (h : ControlOK c u) :
    ∃ r : Bank c w, readBank c u.raw r = u :=
  ⟨_,readBank_encode h⟩

theorem trial_bank {c : Code true} {d : Nat} (hd : staticBound c ≤ d)
    (n k : Nat) (a : Array Bool) (xs : Vec) (j : Nat) :
    let u := trial c d n k a xs j
    ∃ r : Bank c (Word.width d n k), readBank c u.raw r = u :=
  bank_exists (control_trial hd n k a xs j)

end DualColoring.Uniform.Bounded.VM.Scalar
