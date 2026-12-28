import SerialTag32.Economy

/-! One transition for each of the seventeen modes of the compact
controller. The pending byte is chosen before the incoming byte.
Only CHECK, SF and LAST can issue size requests. -/
namespace SerialTag32
namespace Eco
open Source Capacity
variable {m : Nat}
abbrev Reg (m : Nat) := Fin m × Phase
abbrev Action (m : Nat) := Request × Bool × Reg m

def next (i : Fin m) (q : Phase) : Action m := (.idle,false,i,q)
def halted : Instr (Fin m) → Bool
  | .halt => true
  | _ => false

def fallback (i : Fin m) : Instr (Fin m) → Fin m
  | .halt => i
  | .pop _ e _ _ => e
  | .push _ _ j | .jump j => j

def hit : Instr (Fin m) → Code → Option (Code × Fin m)
  | .push s b j, none => some (atom s b,j)
  | .pop s _ z o, some (some (a,b)) =>
      if a = s then some (none, if b then o else z) else none
  | _, _ => none

def editing (p : Program m) (i : Fin m) (done : Bool) (x : Row) : Reg m :=
  if done then (i,.exec (some x) true)
  else match hit (p i) x.1 with
    | none => (i,.exec (some x) false)
    | some (y,j) => (j,.exec (some (y,x.2)) true)

def decideSize (p : Program m) (i : Fin m) (a : Stats) : Action m :=
  if a.1 then next i .sort
  else if !a.2.1 then (.grow,false,i,.gi none false)
  else if !a.2.2 then next i .si
  else (.idle,halted (p i),i,.exec none false)

def save (x y : Row) (par : Bool) : Sym :=
  if !x.2 && y.2 then none else some (x.1,x.2 && par)

def unpackG (b : Bits) := (b[1]?.getD false,b[5]?.getD false)
def filler : Row := hole false
def tick (p : Program m) (i : Fin m) (s : Phase) (b : Bits) : Action m :=
  let x := unpack b
  let y := x.getD filler
  match s with
  | .exec _ done =>
    match x with
    | none => next (if done then i else fallback i (p i)) .turn
    | some r => (.idle,false,editing p i done r)
  | .turn => next i .sort
  | .sort => next i (.pair none y (status y))
  | .pair _ r a =>
    match x with
    | none => next i (.tail r a)
    | some w => next i (.pair (some (low r w)) (high r w) (note a r w))
  | .tail _ a => next i (.check a)
  | .check a => decideSize p i a
  | .gi _ old => next i (.gj (unpackG b).1 (unpackG b).2 old)
  | .gj f a _ =>
    match make f a (unpackG b).1 (unpackG b).2 with
    | none => next i .gt
    | some r => next i (.gi (some r) f)
  | .gt => next i .gf
  | .gf => next i .sort
  | .si => next i (.sj none y false)
  | .sj _ r par =>
    let z := save r y par
    match x with
    | none => next i (.st z)
    | some w => next i (.sj z w (par ^^ r.2))
  | .st _ => next i .sf
  | .sf => (.filterA,false,i,.drain)
  | .drain => if x = some (sep,false) then next i .last else next i .drain
  | .last => (.filterB,false,i,.align filler)
  | .align _ =>
    match x with
    | none => next i .turn
    | some r => next i (.align r)

end Eco
end SerialTag32
