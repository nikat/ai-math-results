import SerialTag32.Blocks

/-! Direct, numbered two-stack programs. Finite indices ensure valid
destinations by construction. The list head is the stack top. -/
namespace SerialTag32
namespace Source

inductive Instr (ι : Type) where
  | push (side bit : Bool) (target : ι)
  | pop (side : Bool) (empty onZero onOne : ι)
  | jump (target : ι)
  | halt
  deriving Repr, DecidableEq

abbrev Program (m : Nat) := Fin m → Instr (Fin m)

structure State (ι : Type) where
  pc : ι
  left : Bits
  right : Bits
  deriving Repr, DecidableEq

variable {ι : Type}

def start (u v : Bits) (m : Nat) : State (Fin (m+1)) := ⟨0,u,v⟩

def choose (e z o : ι) : Option Bool → ι
  | none => e
  | some false => z
  | some true => o

def eval (cmd : Instr ι) (s : State ι) : Option (State ι) :=
  match cmd with
  | .halt => none
  | .jump j => some {s with pc := j}
  | .push false b j => some ⟨j,b::s.left,s.right⟩
  | .push true b j => some ⟨j,s.left,b::s.right⟩
  | .pop false e z o =>
    some ⟨choose e z o s.left.head?,s.left.tail,s.right⟩
  | .pop true e z o =>
    some ⟨choose e z o s.right.head?,s.left,s.right.tail⟩

def step (p : ι → Instr ι) (s : State ι) := eval (p s.pc) s

inductive Halts (p : ι → Instr ι) : State ι → Bits → Bits → Prop where
  | halt (s : State ι) (e : step p s = none) : Halts p s s.left s.right
  | more {s t : State ι} {u v : Bits} (e : step p s = some t)
      (tail : Halts p t u v) : Halts p s u v

def Infinite (p : ι → Instr ι) (s : State ι) : Prop :=
  ∃ f : Nat → State ι, f 0 = s ∧ ∀ i, step p (f i) = some (f (i+1))

def iter (p : ι → Instr ι) (s : State ι) : Nat → State ι
  | 0 => s
  | n+1 => (step p (iter p s n)).getD (iter p s n)

theorem advance (p : ι → Instr ι) (s : State ι) (n : Nat) :
    ∀ u v, Halts p (iter p s n) u v → Halts p s u v := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro u v h
    rw [iter] at h
    cases e : step p (iter p s n) with
    | none => rw [e] at h; exact ih u v h
    | some t => rw [e] at h; exact ih u v (.more e h)

theorem alternatives (p : ι → Instr ι) (s : State ι) :
    (∃ u v, Halts p s u v) ∨ Infinite p s := by
  by_cases ex : ∃ n, step p (iter p s n) = none
  · obtain ⟨n,h⟩ := ex
    exact .inl ⟨_,_,advance _ _ n _ _ (.halt _ h)⟩
  · refine .inr ⟨iter p s,rfl,?_⟩
    intro i
    rw [iter]
    cases e : step p (iter p s i) with
    | none => exact False.elim (ex ⟨i,e⟩)
    | some => rfl

/-- Each live slot stores one bit and a stack identifier. Marks, the
separator and the end token are handled by separate tracks. -/
abbrev Token := Bool × Bool
abbrev Slots := List (Option Token)

def stack (side : Bool) : Slots → Bits
  | [] => []
  | none::xs => stack side xs
  | some (s,b)::xs => if s = side then b :: stack side xs else stack side xs

def view (pc : ι) (xs : Slots) : State ι := ⟨pc,stack false xs,stack true xs⟩

def removeTop (side : Bool) : Slots → Option Bool × Slots
  | [] => (none,[])
  | none::xs =>
    let t := removeTop side xs
    (t.1, none :: t.2)
  | some (s,b)::xs =>
    if s = side then (some b,none::xs)
    else
      let t := removeTop side xs
      (t.1,some (s,b) :: t.2)

theorem pop_correct (side : Bool) (xs : Slots) :
    let result := removeTop side xs
    result.1 = (stack side xs).head? ∧
    stack side result.2 = (stack side xs).tail ∧
    stack (!side) result.2 = stack (!side) xs ∧
    result.2.length = xs.length := by
  induction xs with
  | nil => simp [removeTop,stack]
  | cons hd xs ih =>
    cases hd with
    | none => simpa [removeTop,stack] using ih
    | some t =>
      obtain ⟨s,b⟩ := t
      cases s <;> cases side <;> simp [removeTop,stack] at ih ⊢ <;> exact ih

def edit (cmd : Instr ι) (xs : Slots) : Option (ι × Slots) :=
  match cmd with
  | .halt => none
  | .jump j => some (j,xs)
  | .push side b j => some (j,some (side,b) :: xs.tail)
  | .pop side e z o =>
    let out := removeTop side xs
    some (choose e z o out.1,out.2)

/-- A canonical queue begins with a hole. The first push needs only
that hypothesis. Pop scans arbitrary interleavings of the two stacks. -/
theorem edit_correct (cmd : Instr ι) (pc : ι) (xs : Slots) :
    (edit cmd (none :: xs)).map (fun w => view w.1 w.2) =
      eval cmd (view pc (none::xs)) := by
  cases cmd with
  | halt => rfl
  | jump => rfl
  | push side b j => cases side <;> rfl
  | pop side e z o =>
    obtain ⟨a,b,c,_⟩ := pop_correct side (none::xs)
    cases side <;> simp only [Bool.not_false,Bool.not_true] at c <;>
      simp only [edit, Option.map_some, view, eval, a, b, c]

end Source
end SerialTag32
