import SerialTag32.WideCode

/-! The compact controller's slot alphabet. In the payload track the
outer none is a hole, some none is the separator. A separate, unmarked
end byte terminates the row. -/
namespace SerialTag32
namespace Eco
open Source

abbrev Code := Option (Option Token)
abbrev Row := Code × Bool
abbrev Sym := Option Row
abbrev Rows := List Row
def sep : Code := some none
def atom (s b : Bool) : Code := some (some (s,b))
def hole (f : Bool) : Row := (none,f)
def stop := Codec.byte false false false true
def raw6 : Bits := [false,false,false,false,false,true,true,false]
def raw5 : Bits := [false,false,false,false,false,true,false,true]

def make (m x y z : Bool) : Sym :=
  if x then some (if y then sep else atom true z,m)
  else if y then some (atom false z,m)
  else if z then none else some (hole m)

def unpack (v : Bits) : Sym :=
  make (v[0]?.getD false) (v[2]?.getD false) (v[4]?.getD false) (v[6]?.getD false)

def byte : Row → Bits
  | (none,m) => Codec.byte m false false false
  | (some none,m) => Codec.byte m true true false
  | (some (some (s,b)),m) => Codec.byte m s (!s) b

def send : Sym → Bits
  | none => stop
  | some x => byte x

theorem unpack_byte (x : Row) : unpack (byte x) = some x := by
  rcases x with ⟨_ | (_ | ⟨s,b⟩),m⟩
  · rfl
  · rfl
  · cases s <;> rfl

theorem unpack_stop : unpack stop = none := rfl

theorem byte_ok (x : Row) : Wide.Byte (byte x) := by
  rcases x with ⟨_ | (_ | ⟨s,b⟩),m⟩ <;> exact ⟨rfl,rfl⟩

theorem send_ok (x : Sym) : Wide.Byte (send x) := by
  cases x with
  | none => exact ⟨rfl,rfl⟩
  | some r => exact byte_ok r

def data (xs : Rows) : Bits := xs.flatMap byte
def stream (xs : Rows) := data xs ++ stop

@[simp] theorem data_cons (x : Row) (xs : Rows) :
    data (x::xs) = byte x ++ data xs := rfl

@[simp] theorem data_append (xs ys : Rows) :
    data (xs ++ ys) = data xs ++ data ys := by simp [data]

@[simp] theorem data_nil : data [] = [] := rfl

@[simp] theorem data_len (xs : Rows) : (data xs).length = 8*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [data_cons,List.length_append,(byte_ok x).1,ih,List.length_cons];omega

@[simp] theorem stream_len (xs : Rows) : (stream xs).length = 8*(xs.length+1) := by
  rw [stream,List.length_append,data_len,show stop.length = 8 by rfl];omega

theorem safe (xs : Rows) : Wide.Safe (stream xs) := by
  induction xs with
  | nil =>
    intro j hj
    change 8*j+7 < 8 at hj
    rw [show j=0 by omega];rfl
  | cons x xs ih =>
    rw [stream,data_cons,List.append_assoc]
    exact Wide.safe_cons (byte_ok x) ih

abbrev Stats := Bool × Bool × Bool
def status (x : Row) : Stats := (false,x.1.isNone,x.1.isSome && !x.2)
def swap (x y : Row) := x.1.isSome && y.1.isNone
def dirty (x y : Row) := swap x y || (x.2 && !y.2)
def low (x y : Row) : Row := (if swap x y then y.1 else x.1,x.2 && y.2)
def high (x y : Row) : Row := (if swap x y then x.1 else y.1,x.2 || y.2)
def note (a : Stats) (x y : Row) : Stats :=
  (a.1 || dirty x y, a.2.1 || y.1.isNone, a.2.2 || (y.1.isSome && !y.2))

inductive Phase where
  | exec (q : Sym) (done : Bool)
  | turn
  | sort
  | pair (q : Sym) (x : Row) (a : Stats)
  | tail (x : Row) (a : Stats)
  | check (a : Stats)
  | gi (q : Sym) (m : Bool)
  | gj (m x old : Bool)
  | gt
  | gf
  | si
  | sj (q : Sym) (x : Row) (par : Bool)
  | st (q : Sym)
  | sf
  | drain
  | last
  | align (q : Row)
  deriving Repr, DecidableEq

def outgoing : Phase → Bits
  | .exec q _ | .pair q _ _ | .sj q _ _ | .st q | .gi q _ => send q
  | .tail x _ | .align x => byte x
  | .gj _ _ f => byte (hole f)
  | .gt => byte (hole true)
  | .sf => raw6
  | .last => raw5
  | .drain => byte (hole false)
  | _ => stop

end Eco
end SerialTag32
