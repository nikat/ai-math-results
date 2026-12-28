import SerialTag32.Sorting

/-! Instruction boundaries with an explicit capacity. This semantics
uses one complete edit, compaction and reallocation per transition.
The physical streaming implementation is a separate obligation. -/
namespace SerialTag32
namespace Stacks
open Source Sorting
variable {ι : Type}

structure Frame (ι : Type) where
  pc : ι
  cap : Nat
  slots : Slots
  deriving Repr, DecidableEq

def read (f : Frame ι) := view f.pc f.slots
def size (s : State ι) := s.left.length + s.right.length

def Fits (C n : Nat) : Prop :=
  (∃ k : Nat, C = 2^k) ∧ C/4 < n+2 ∧ n+2 < C

def well (f : Frame ι) : Prop :=
  Fits f.cap (size (read f)) ∧ f.slots.length + 2 = f.cap ∧ depth f.slots = 0

def initCap (n : Nat) := 2^((n+2).log2+1)

theorem initial_fits (n : Nat) : Fits (initCap n) n := by
  refine ⟨⟨_,rfl⟩,?_,Nat.lt_log2_self⟩
  have h := Nat.log2_self_le (n := n+2) (by omega)
  rw [initCap, Nat.pow_succ]
  omega

def adjust (C n : Nat) := if n+2 = C then 2*C else if n+2 ≤ C/4 then C/2 else C

theorem change {C n n' : Nat} (h : Fits C n) (a : n' ≤ n+1) (b : n ≤ n'+1) :
    Fits (adjust C n') n' := by
  obtain ⟨⟨k,e⟩,hl,hr⟩ := h
  unfold adjust
  split
  · exact ⟨⟨k+1,by rw [e,Nat.pow_succ, Nat.mul_comm]⟩, by omega, by omega⟩
  split
  · cases k with
    | zero => simp at e; omega
    | succ k =>
      rw [Nat.pow_succ] at e
      exact ⟨⟨k,by omega⟩,by omega,by omega⟩
  · exact ⟨⟨k,e⟩,by omega,by omega⟩

theorem stack_count (xs : Slots) :
    (contents xs).length = (stack false xs).length + (stack true xs).length := by
  induction xs with
  | nil => rfl
  | cons hd xs ih =>
    rcases hd with _ | ⟨s,b⟩
    · exact ih
    · cases s <;> simp [contents,stack] <;> omega

theorem stack_map (s : Bool) (xs : Slots) :
    stack s ((contents xs).map some) = stack s xs := by
  induction xs with
  | nil => rfl
  | cons hd xs ih =>
    rcases hd with _ | ⟨t,b⟩
    · exact ih
    · simp [stack,contents,ih]

def place (C : Nat) (xs : Slots) : Slots :=
  List.replicate (C - ((contents xs).length+2)) none ++ (contents xs).map some

theorem pad (s : Bool) (n : Nat) (xs : Slots) :
    stack s (List.replicate n none ++ xs) = stack s xs := by
  induction n <;> simp [List.replicate_succ,stack, *]

theorem placed (s : Bool) (C : Nat) (xs : Slots) :
    stack s (place C xs) = stack s xs := by rw [place,pad,stack_map]

theorem ready (C : Nat) (pc : ι) (xs : Slots) (h : Fits C (size (view pc xs))) :
    well ⟨pc,C,place C xs⟩ := by
  have fit : (contents xs).length + 2 < C := by
    rw [stack_count]; exact h.2.2
  refine ⟨by simpa only [read,view,size,placed] using h,?_,?_⟩
  · simp only [place,List.length_append,List.length_map,List.length_replicate]; omega
  · have nohole (ys : List Token) : holes (ys.map some) = 0 := by
      induction ys <;> simp [holes, *]
    have aux (n : Nat) : depth (List.replicate n none ++ (contents xs).map some) = 0 := by
      induction n with
      | zero => exact solid _ (nohole _)
      | succ n ih => simpa [List.replicate_succ,depth] using ih
    exact aux _

theorem first {f : Frame ι} (h : well f) : ∃ xs, f.slots = none :: xs := by
  have pos : 0 < holes f.slots := by
    have a := count f.slots
    rw [stack_count] at a
    obtain ⟨⟨_,_,b⟩,c,_⟩ := h
    unfold read size view at b; dsimp only at b
    omega
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have eq := sorted _ h.2.2
  rw [normal,e,List.replicate_succ,List.cons_append] at eq
  exact ⟨_,eq⟩

def inputSlots (u v : Bits) : Slots :=
  u.map (fun b => some (false,b)) ++ v.map (fun b => some (true,b))

theorem input_read (u v : Bits) :
    stack false (inputSlots u v) = u ∧ stack true (inputSlots u v) = v := by
  induction u with
  | nil => induction v <;> simp_all [inputSlots,stack]
  | cons b u ih => simp [inputSlots,stack] at ih ⊢; exact ih

def init (s : State ι) : Frame ι :=
  let C := initCap (size s)
  ⟨s.pc,C,place C (inputSlots s.left s.right)⟩

theorem begin_ok (s : State ι) : well (init s) ∧ read (init s) = s := by
  have a := input_read s.left s.right
  have e : view s.pc (inputSlots s.left s.right) = s := by simp [view,a.1,a.2]
  refine ⟨ready _ _ _ (by rw [e]; exact initial_fits _),?_⟩
  simpa only [init,read,view,placed] using e

theorem delta {cmd : Instr ι} {s t : State ι} (h : eval cmd s = some t) :
    size t ≤ size s + 1 ∧ size s ≤ size t + 1 := by
  cases cmd with
  | halt => contradiction
  | jump j => simp [eval] at h; subst t; simp [size]
  | push side b j =>
    cases side <;> simp [eval] at h <;> subst t <;> simp [size] <;> omega
  | pop side e z o =>
    cases side <;> simp [eval] at h <;> subst t <;> simp [size] <;> omega

def rebuild (C : Nat) (out : ι × Slots) : Frame ι :=
  let ys := rounds out.2.length out.2
  let c := adjust C ((contents ys).length)
  ⟨out.1,c,place c ys⟩

theorem reordered (xs : Slots) (n : Nat) :
    contents (rounds n xs) = contents xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => rw [rounds,ih,(pass xs).1]

theorem view_rounds (pc : ι) (xs : Slots) (n : Nat) :
    view pc (rounds n xs) = view pc xs := by
  have eq (s : Bool) : stack s (rounds n xs) = stack s xs := by
    rw [← stack_map s (rounds n xs),reordered,stack_map]
  simp only [view,eq]

theorem rebuild_read (C : Nat) (out : ι × Slots) :
    read (rebuild C out) = view out.1 out.2 := by
  simpa only [rebuild,read,view,placed] using view_rounds out.1 out.2 out.2.length

def move (p : ι → Instr ι) (f : Frame ι) : Option (Frame ι) :=
  (edit (p f.pc) f.slots).map (rebuild f.cap)

theorem simulate (p : ι → Instr ι) (f : Frame ι) (h : well f) :
    (move p f).map read = Source.step p (read f) ∧
    ∀ g, move p f = some g → well g := by
  obtain ⟨xs,eq⟩ := first h
  have a : (edit (p f.pc) f.slots).map (fun w => view w.1 w.2) =
      eval (p f.pc) (read f) := by
    rw [read,eq,edit_correct]
  unfold move
  cases e : edit (p f.pc) f.slots with
  | none => rw [e] at a; exact ⟨a,by simp⟩
  | some out =>
    rw [e,Option.map_some] at a
    refine ⟨by rw [Option.map_some,Option.map_some,rebuild_read]; exact a,?_⟩
    intro g he
    simp only [Option.map_some, Option.some.injEq] at he
    subst g
    have d := delta a.symm
    unfold rebuild
    apply ready
    rw [reordered,view_rounds,stack_count]
    exact change h.1 d.1 d.2

end Stacks
end SerialTag32
