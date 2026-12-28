import SerialTag32.Doubled

/-! A source instruction is a single scan over interleaved stacks with
holes. Send a new leading slot, edit each existing slot once, and end
the scan with a terminator. The physical input has one spare byte. -/
namespace SerialTag32
namespace Wide
open Source
variable {m : Nat}

inductive Cursor (m : Nat) where
  | seek (i : Fin m)
  | go (j : Fin m)
  | stop

def openRow (p : Program m) (i : Fin m) : Slot × Cursor m :=
  match p i with
  | .push s b j => (some (s,b),.go j)
  | .pop .. => (none,.seek i)
  | .jump j => (none,.go j)
  | .halt => (none,.stop)

def accept (p : Program m) (c : Cursor m) (x : Slot) : Slot × Cursor m :=
  match c with
  | .seek i =>
    match p i, x with
    | .pop side _ z o, some (s,b) =>
      if s = side then (none,.go (if b then o else z)) else (x,c)
    | _, _ => (x,c)
  | _ => (x,c)

def target (p : Program m) : Cursor m → Option (Fin m)
  | .go j => some j
  | .stop => none
  | .seek i => match p i with
    | .pop _ e _ _ => some e
    | _ => none

def scan (p : Program m) (c : Cursor m) : Slots → Slots × Option (Fin m)
  | [] => ([],target p c)
  | x::xs =>
    let a := accept p c x
    let r := scan p a.2 xs
    (a.1::r.1,r.2)

def execute (p : Program m) (i : Fin m) (xs : Slots) : Slots × Option (Fin m) :=
  let a := openRow p i
  let r := scan p a.2 xs
  (a.1::r.1,r.2)

theorem skip_go (p : Program m) (j : Fin m) (xs : Slots) :
    scan p (.go j) xs = (xs,some j) := by
  induction xs <;> simp [scan,accept,target, *]

theorem skip_stop (p : Program m) (xs : Slots) :
    scan p .stop xs = (xs,none) := by
  induction xs <;> simp [scan,accept,target, *]

theorem searching (p : Program m) (i : Fin m) (s : Bool) (e z o : Fin m)
    (h : p i = .pop s e z o) (xs : Slots) :
    scan p (.seek i) xs =
      ((removeTop s xs).2,some (choose e z o (removeTop s xs).1)) := by
  induction xs with
  | nil => simp [scan,target,h,removeTop,choose]
  | cons x xs ih =>
    rcases x with _ | ⟨a,b⟩
    · simp [scan,accept,h,ih,removeTop]
    · by_cases eq : a = s
      · cases b <;> simp [scan,accept,h,eq,skip_go,removeTop,choose]
      · simp [scan,accept,h,eq,ih,removeTop]

theorem semantics (p : Program m) (i : Fin m) (xs : Slots) :
    (execute p i xs).2.map (fun j => view j (execute p i xs).1) =
      Source.step p (view i xs) := by
  change _ = eval (p i) (view i xs)
  cases h : p i with
  | halt => simp [execute,openRow,h,skip_stop,eval]
  | jump j => simp [execute,openRow,h,skip_go,eval,view,stack]
  | push s b j => cases s <;> simp [execute,openRow,h,skip_go,eval,view,stack]
  | pop s e z o =>
    have eq := searching p i s e z o h xs
    obtain ⟨a,b,c,_⟩ := pop_correct s xs
    cases s <;> simp only [Bool.not_false,Bool.not_true] at c <;>
      simp only [execute,openRow,h,eq,Option.map_some,view,eval,stack,a,b,c]

theorem halt_read (p : Program m) (i : Fin m) (xs : Slots)
    (stop : Source.step p (view i xs) = none) : (execute p i xs).1 = none::xs := by
  change eval (p i) (view i xs) = none at stop
  cases h : p i with
  | halt => simp [execute,openRow,h,skip_stop]
  | jump => simp [h,eval] at stop
  | push s => cases s <;> simp [h,eval] at stop
  | pop s => cases s <;> simp [h,eval] at stop

theorem view_thin (i : Fin m) (xs : Slots) : view i (thin xs) = view i xs := by
  simp [view,thin_stack]

end Wide
end SerialTag32
