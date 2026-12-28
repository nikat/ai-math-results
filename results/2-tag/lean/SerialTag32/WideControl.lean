import SerialTag32.WideEdit

/-! Finite logic for one fixed program. The controller stores an
eight-bit pending output and a finite cursor. Its width is independent
of the input, elapsed time and available memory. -/
namespace SerialTag32
namespace Wide
open Source ByteMachine
variable {m : Nat}

def number : Cursor m → Nat
  | .seek i => i.val
  | .go i => m + i.val
  | .stop => 2*m

def unnumber (m i : Nat) : Cursor m :=
  if h : i < m then .seek ⟨i,h⟩
  else if g : i-m < m then .go ⟨i-m,g⟩ else .stop

theorem unnumber_number (c : Cursor m) : unnumber m (number c) = c := by
  cases c with
  | seek i => simp [unnumber,number,i.isLt]
  | go i => simp [unnumber,number,show ¬m+i.val<m by omega,i.isLt]
  | stop => simp [unnumber,number,show ¬2*m<m by omega,show ¬2*m-m<m by omega]

def addr (c : Cursor m) :=
  List.replicate (number c) true ++ List.replicate (2*m-number c) false

theorem addr_length (c : Cursor m) : (addr c).length = 2*m := by
  have e : number c ≤ 2*m := by cases c <;> simp [number] <;> omega
  simp [addr];omega

def cursor (m : Nat) (s : Bits) := unnumber m (s.filter id).length

theorem cursor_addr (c : Cursor m) : cursor m (addr c) = c := by
  have t (i : Nat) : (List.replicate i true).filter id = List.replicate i true := by
    induction i <;> simp [List.replicate_succ, *]
  have f (i : Nat) : (List.replicate i false).filter id = [] := by
    induction i <;> simp [List.replicate_succ, *]
  simp only [cursor,addr,List.filter_append,t,f,List.append_nil,List.length_replicate,
    unnumber_number]

def reg (q : Bits) (c : Cursor m) := q ++ addr c
def entry (p : Program m) (i : Fin m) :=
  reg (tag (openRow p i).1) (openRow p i).2

def flush (p : Program m) (c : Cursor m) : Result :=
  match target p c with
  | none => ⟨.idle,true,reg last c⟩
  | some j => ⟨.grow,false,entry p j⟩

def tick (p : Program m) (c : Cursor m) (q d : Bits) : Result :=
  if q = last then flush p c
  else match symbol d with
    | none => ⟨.idle,false,reg last c⟩
    | some x =>
      let y := accept p c x
      ⟨.idle,false,reg (tag y.1) y.2⟩

def device (p : Program m) : Machine :=
  ⟨8+2*m,fun s => s.take 8, fun s d => tick p (cursor m (s.drop 8)) (s.take 8) d⟩

theorem len (p : Program m) (q : Bits) (h : Byte q) (c : Cursor m) :
    (reg q c).length = (device p).width := by
  rw [reg,List.length_append,h.1,addr_length];rfl

theorem entry_len (p : Program m) (i : Fin m) :
    (entry p i).length = (device p).width := len p _ (tagByte _) _

theorem sends (p : Program m) (q : Bits) (h : Byte q) (c : Cursor m) :
    (device p).send (reg q c) = q := by
  change (q ++ addr c).take 8 = q
  rw [← h.1,List.take_left]

theorem reacts (p : Program m) (q : Bits) (h : Byte q) (c : Cursor m) (d : Bits) :
    (device p).react (reg q c) d = tick p c q d := by
  change tick p (cursor m ((q ++ addr c).drop 8)) ((q ++ addr c).take 8) d = _
  rw [← h.1,List.take_left,List.drop_left,cursor_addr]

theorem ordinary {n : Nat} (p : Program m) (c : Cursor m) (q : Slot) (d v : Bits)
    (h : Buffer n (d ++ v)) (hd : Byte d) (s : Bits) (l : s.length = (device p).width)
    (a : tick p c (tag q) d = ⟨.idle,false,s⟩) (t : Bool) :
    Buffer n (v ++ tag q) ∧
    Edge (device p) (Fifo.config n (reg (tag q) c) (d ++ v) t false) false
      (Fifo.config n s (v ++ tag q) t false) := by
  have out := sends p _ (tagByte q) c
  have z := Wide.idle (device p) _ d v h hd (by rw [out];exact tagByte q)
    s false ((reacts p _ (tagByte q) c d).trans a) l t
  rw [out] at z
  exact z

end Wide
end SerialTag32
