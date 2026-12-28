import SerialTag32.Stacks
import SerialTag32.Exchange

/-! Encode the two top-first stacks in the two logical rings, then read
them back at a report. The decoder only takes the current physical word.
It validates the payload by re-encoding it. -/
namespace SerialTag32
namespace Codec
open Source Stacks Memory
variable {ι : Type}

def byte (m x y z : Bool) : Bits := [m,false,x,false,y,false,z,false]

def slot (m : Bool) : Option Token → Bits
  | none => byte m false false false
  | some (s,b) => byte m s (!s) b

def layout (C : Nat) : Slots → Bits
  | [] => byte (decide (1 < C/4)) true true false ++ byte false false false true
  | x :: xs => slot (decide (xs.length + 2 < C/4)) x ++ layout C xs

theorem layout_len (C : Nat) (xs : Slots) :
    (layout C xs).length = 8*(xs.length+2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have len (m : Bool) : (slot m x).length = 8 := by
      rcases x with _ | ⟨s,b⟩ <;> rfl
    rw [layout,List.length_append,len,ih,List.length_cons]
    omega

def parse : Bits → Slots
  | _ :: _ :: x :: _ :: y :: _ :: z :: _ :: bs =>
    if x && y then [] else (if x || y then some (x,z) else none) :: parse bs
  | _ => []

theorem parse_layout (C : Nat) (xs : Slots) : parse (layout C xs) = xs := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    rcases h with _ | ⟨s,b⟩
    · exact congrArg (none :: ·) ih
    · cases s <;> exact congrArg (_ :: ·) ih

/-- The payload filter checks the size, slot codes, mark positions,
holes, separator, end and all zero padding. -/
def readBits (bs : Bits) : Option (Bits × Bits) :=
  let xs := parse bs
  let C := xs.length + 2
  let n := (Sorting.contents xs).length
  if C = 2^C.log2 ∧ C/4 < n+2 ∧ n+2 < C ∧ Sorting.depth xs = 0 ∧ bs = layout C xs
  then some (stack false xs,stack true xs)
  else none

theorem recover (f : Frame ι) (h : well f) :
    readBits (layout f.cap f.slots) = some ((read f).left,(read f).right) := by
  obtain ⟨⟨⟨k,e⟩,a,b⟩,c,d⟩ := h
  have eq : f.cap = 2^f.cap.log2 := by rw [e,Nat.log2_two_pow]
  have n : (Sorting.contents f.slots).length = size (read f) := stack_count _
  simp only [readBits,parse_layout,c,n]
  split
  · rfl
  · next bad => exact False.elim (bad ⟨eq,a,b,d,True.intro⟩)

def right (C : Nat) (bs : Bits) := bs.drop (4*C)
def left (C : Nat) (bs : Bits) :=
  List.zipWith (· ^^ ·) (bs.take (4*C)) (right C bs)

theorem cancel (u v : Bits) (h : u.length = v.length) :
    List.zipWith (· ^^ ·) (List.zipWith (· ^^ ·) u v) v = u := by
  induction u generalizing v with
  | nil => rfl
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons,ih _ h]
      cases x <;> cases y <;> rfl

theorem split_stream (C : Nat) (bs : Bits) (h : bs.length = 8*C) :
    (left C bs).length = 4*C ∧ (right C bs).length = 4*C ∧
    stream (left C bs) (right C bs) = bs := by
  have l : (bs.take (4*C)).length = 4*C := by rw [List.length_take]; omega
  have r : (right C bs).length = 4*C := by rw [right,List.length_drop]; omega
  refine ⟨by rw [left,List.length_zipWith,l,r,Nat.min_self],r,?_⟩
  rw [stream,left,cancel _ _ (l.trans r.symm),right,List.take_append_drop]

def banks (t k : Bool) (f : Frame ι) : Banks :=
  let bs := layout f.cap f.slots
  mem t k (left f.cap bs) (right f.cap bs)

def decode (w : Word) := (observe w).bind fun data => readBits (readStream data)

theorem read_report (t k : Bool) (f : Frame ι) (h : well f) (extra : Banks)
    (data : List Cell) (he : ∀ d v, (d,v) ∈ banks t k f ++ extra → unpack d data = v) :
    readBits (readStream data) = some ((read f).left,(read f).right) := by
  obtain ⟨a,b,c⟩ := split_stream f.cap (layout f.cap f.slots)
    (by rw [layout_len,h.2.1])
  obtain ⟨j,e⟩ := h.1.1
  have sizeEq : 4*f.cap = 2^(2+j) := by rw [e,Nat.pow_add]
  unfold banks at he
  rw [readStream_spec ⟨_,a.trans sizeEq⟩ ⟨_,b.trans sizeEq⟩ he,c,recover f h]

def Exact (w : Word) (u v : Bits) : Prop :=
  ∃ t last, t < last ∧
    (∀ i, decode (run i w) = if i = t then some (u,v) else none) ∧
    (∀ i < last, SerialTag32.step (run i w) ≠ none) ∧ run last w = [Letter.E]

theorem correct {w : Word} {data : List Cell} {i last : Nat}
    (finish : Finished w data i last) (t k : Bool) (f : Frame ι) (h : well f)
    (extra : Banks) (he : ∀ d v, (d,v) ∈ banks t k f ++ extra → unpack d data = v) :
    Exact w (read f).left (read f).right := by
  refine ⟨i,last,finish.later,?_,finish.live,finish.stop⟩
  intro j
  by_cases eq : j = i
  · subst j
    simp only [decode,finish.answer,Option.bind_some,ite_true]
    exact read_report t k f h extra data he
  · have no : marker (run j w) = false := by
      cases e : marker (run j w) with
      | false => rfl
      | true => exact False.elim (eq ((finish.unique j).mp e))
    simp [decode,no_marker no,eq]

theorem silent {w : Word} (h : Diverges w) (i : Nat) : decode (run i w) = none := by
  simp [decode,no_marker (h i).2]

end Codec
end SerialTag32
