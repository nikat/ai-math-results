import DualColoring.BoundedVM

/-!
# Finite control and stack space

The program supplies a read-only table of instruction pointers and
immediate operands. The table and all bounds derived from it are
independent of the word width and the input. Repeated passes through a
loop use the same body and the same continuation slot.
-/

namespace DualColoring.Uniform.Bounded.VM
open Machine (Op)

inductive Item where
  | code {b} (c : Code b)
  | op (o : Op)
  | literal (i : Nat)
  | exponent (d : Nat)

/-- A finite list of all program fragments, including the static operands
that can occur on a continuation after its parent instruction has left
the dispatch register. -/
def rom : {b : Bool} → Code b → List Item
  | b, .arg => [.code (b := b) .arg]
  | b, .lit i => [.code (b := b) (.lit i),.literal i]
  | b, .bound d => [.code (b := b) (.bound d),.exponent d]
  | _, .calc o x y z => .code (.calc o x y z) :: .op o :: (rom x ++ rom y ++ rom z)
  | _, .up x => .code (.up x) :: rom x
  | _, .use x f => .code (.use x f) :: (rom x ++ rom f)
  | _, .save x f => .code (.save x f) :: (rom x ++ rom f)
  | _, .build d a f => .code (.build d a f) :: .exponent d :: (rom a ++ rom f)
  | _, .map d a f => .code (.map d a f) :: .exponent d :: (rom a ++ rom f)
  | _, .fold d a z f => .code (.fold d a z f) :: .exponent d :: (rom a ++ rom z ++ rom f)
  | _, .dense t f => .code (.dense t f) :: (rom t ++ rom f)

theorem rom_self {b : Bool} (c : Code b) : Item.code c ∈ rom c := by
  cases c <;> simp only [rom,List.mem_cons_self]

def Item.value : Item → Nat
  | .literal i | .exponent i => i
  | _ => 0

def maxValue : List Item → Nat
  | [] => 0
  | x :: xs => max x.value (maxValue xs)

theorem item_le {x : Item} {xs : List Item} (h : x ∈ xs) : x.value ≤ maxValue xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [maxValue]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

variable {b : Bool} {w : Nat}

/-- A single static bound covers instruction addresses, literal values,
loop exponents and the continuation depth. -/
def staticBound (c : Code b) := max (rom c).length (maxValue (rom c))

theorem staticBound_lt (c : Code b) {d : Nat} (hd : staticBound c ≤ d) (n k : Nat) :
    staticBound c < 2^Word.width d n k := by
  have h : staticBound c < 2^d := Nat.lt_of_le_of_lt hd Nat.lt_two_pow_self
  refine Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right Nat.zero_lt_two ?_)
  have le : d ≤ d * ((n+2).log2+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold Word.width
  omega

theorem address_of_mem {c : Code b} {x : Item} (h : x ∈ rom c)
    (hw : staticBound c < 2^w) :
    x.value < 2^w ∧ ∃ i : Word w, (rom c)[i.val]? = some x := by
  unfold staticBound at hw
  refine ⟨Nat.lt_of_le_of_lt (item_le h) (by omega),?_⟩
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i,by omega⟩,(List.getElem?_eq_getElem hi).trans (congrArg some eq)⟩

/-- All static operands in one saved continuation. -/
def Frame.items : Frame w → List Item
  | .first o y z _ => .op o :: (rom y ++ rom z)
  | .second o _ z _ => .op o :: rom z
  | .third o _ _ => [.op o]
  | .applyTo f | .saveIn f _ | .dense f _ => rom f
  | .start _ d f _ | .seeded d _ f _ => .exponent d :: rom f
  | .seedOf d z f _ => .exponent d :: (rom z ++ rom f)
  | .decoded _ _ f _ _ | .resume _ f _ _ _ => rom f

def State.frames : State w → Stack w
  | .enter _ _ _ r | .ret _ _ r | .loop _ _ _ _ _ _ r | .decode _ _ r => r

def State.items : State w → List Item
  | .enter _ c _ r | .loop _ _ c _ _ _ r => rom c ++ r.flatMap Frame.items
  | .ret _ _ r | .decode _ _ r => r.flatMap Frame.items

/-- Each suspended instruction has its own budget measured from its
position in the stack. Restoring a loop frame reinstates the same bound. -/
private def peak : Stack w → Nat
  | [] => 0
  | f :: r => max (f.items.length + 1 + r.length) (peak r)

private def State.active : State w → Nat
  | .enter _ c _ _ => (rom c).length
  | .loop _ _ f _ _ _ _ => (rom f).length + 1
  | .ret _ _ _ | .decode _ _ _ => 0

private def State.potential (s : State w) : Nat :=
  max (s.active + s.frames.length) (peak s.frames)

private theorem next_control (n k : Word w) (s : State w) :
    (next n k s).potential ≤ s.potential ∧ (next n k s).items ⊆ s.items := by
  cases s
  case' enter _ c _ _ => cases c
  case' ret _ _ r =>
    cases r
    case' cons f _ =>
      cases f
      case' resume a _ _ _ _ => cases a
  case' loop _ a _ _ _ _ _ =>
    simp only [next.eq_def]
    split <;> cases a
  case' decode =>
    simp only [next.eq_def]
    split
  all_goals
    simp only [next,State.potential,State.active,State.frames,peak,State.items,Frame.items,
      rom,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil]
    constructor
    · omega
    · intro i hi
      try simp only [List.mem_cons,List.mem_append,List.not_mem_nil] at hi ⊢
      grind

private theorem execute_control (n k : Word w) (j : Nat) (s : State w) :
    (execute n k j s).potential ≤ s.potential ∧ (execute n k j s).items ⊆ s.items := by
  induction j generalizing s with
  | zero => exact ⟨Nat.le_refl _, fun _ h => h⟩
  | succ j ih =>
    obtain ⟨le,sub⟩ := next_control n k s
    obtain ⟨le',sub'⟩ := ih (next n k s)
    exact ⟨Nat.le_trans le' le, sub'.trans sub⟩

/-- The initial program fixes the maximum stack depth and the set of
control labels for every prefix of execution, including idle steps. -/
theorem control (n k : Word w) (j : Nat) (S : Heap.Store w) (c : Code b) (x : Heap.Handle w) :
    let u := execute n k j (.enter S c x [])
    u.frames.length ≤ (rom c).length ∧ u.items ⊆ rom c := by
  let s := State.enter S c x []
  obtain ⟨le,sub⟩ := execute_control n k j s
  have e : s.potential = (rom c).length := by
    simp [s,State.potential,State.active,State.frames,peak]
  rw [e] at le
  have h (u : State w) : u.frames.length ≤ u.potential :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_left _ _)
  exact ⟨Nat.le_trans (h _) le,by simpa only [s,State.items,List.flatMap_nil,List.append_nil] using sub⟩

theorem control_words (n k : Word w) (j : Nat) (S : Heap.Store w) (c : Code b)
    (x : Heap.Handle w) (hw : staticBound c < 2^w) :
    let u := execute n k j (.enter S c x [])
    u.frames.length < 2^w ∧ ∀ a ∈ u.items, a.value < 2^w ∧ ∃ i : Word w, (rom c)[i.val]? = some a := by
  obtain ⟨stack,sub⟩ := control n k j S c x
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans stack (Nat.le_max_left _ _)) hw,
    fun _ h => address_of_mem (sub h) hw⟩

end DualColoring.Uniform.Bounded.VM
