import SerialTag32.EcoTick

/-! The controller state has a five-bit mode, two four-bit cells, three
flags and a binary program address. Codes are serialized low bit first. -/
namespace SerialTag32
namespace Eco
open Source
variable {m : Nat}

def binary : Nat → Nat → Bits
  | 0,_ => []
  | n+1,i => decide (i%2=1) :: binary n (i/2)
def value : Bits → Nat
  | [] => 0
  | b::xs => b.toNat + 2*value xs

@[simp] theorem binary_len (n i : Nat) : (binary n i).length = n := by
  induction n generalizing i <;> simp [binary, *]

theorem value_binary (n i : Nat) (h : i < 2^n) : value (binary n i) = i := by
  induction n generalizing i with
  | zero => simp at h;exact h.symm
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [binary,value,ih _ (by omega)]
    by_cases e : i%2=1 <;> simp [e] <;> omega

def nibble : Sym → Bits
  | none => [true,false,false,false]
  | some (none,f) => [false,false,false,f]
  | some (some none,f) => [false,true,true,f]
  | some (some (some (s,b)),f) => [b,!s,s,f]

def from4 : Bits → Sym
  | z::y::x::f::_ => make f x y z
  | _ => none

@[simp] theorem size4 (q : Sym) : (nibble q).length = 4 := by
  rcases q with _ | ⟨_ | (_ | ⟨s,b⟩),m⟩ <;> rfl

@[simp] theorem get4 (q : Sym) : from4 (nibble q) = q := by
  rcases q with _ | ⟨_ | (_ | ⟨s,b⟩),m⟩
  · rfl
  · rfl
  · rfl
  · cases s <;> rfl

def bits3 (a : Stats) : Bits := [a.1,a.2.1,a.2.2]
def flags (v : Bits) : Stats := (v[0]?.getD false,v[1]?.getD false,v[2]?.getD false)
def z : Stats := (false,false,false)
def form : Phase → Nat × Sym × Sym × Stats
  | .exec q d => (0,q,none,d,false,false)
  | .turn => (1,none,none,z)
  | .sort => (2,none,none,z)
  | .pair q x a => (3,q,some x,a)
  | .tail x a => (4,some x,none,a)
  | .check a => (5,none,none,a)
  | .gi q f => (6,q,none,f,false,false)
  | .gj f x old => (7,none,none,f,x,old)
  | .gt => (8,none,none,z)
  | .gf => (9,none,none,z)
  | .si => (10,none,none,z)
  | .sj q x d => (11,q,some x,d,false,false)
  | .st q => (12,q,none,z)
  | .sf => (13,none,none,z)
  | .drain => (14,none,none,z)
  | .last => (15,none,none,z)
  | .align x => (16,some x,none,z)

def restore (i : Nat) (q x : Sym) (a : Stats) : Phase :=
  match i with
  | 0 => .exec q a.1
  | 1 => .turn
  | 2 => .sort
  | 3 => .pair q (x.getD filler) a
  | 4 => .tail (q.getD filler) a
  | 5 => .check a
  | 6 => .gi q a.1
  | 7 => .gj a.1 a.2.1 a.2.2
  | 8 => .gt
  | 9 => .gf
  | 10 => .si
  | 11 => .sj q (x.getD filler) a.1
  | 12 => .st q
  | 13 => .sf
  | 14 => .drain
  | 15 => .last
  | _ => .align (q.getD filler)

def width (m : Nat) := m.log2+1
def addr (i : Fin (m+1)) := binary (width m) i.val
def pc (m : Nat) (s : Bits) : Fin (m+1) :=
  if h : value s < m+1 then ⟨value s,h⟩ else 0

theorem pc_addr (i : Fin (m+1)) : pc m (addr i) = i := by
  have a : i.val < 2^width m := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) Nat.lt_log2_self
  simp [pc,addr,value_binary _ _ a,i.isLt]

def reg (i : Fin (m+1)) (s : Phase) :=
  let (k,q,x,a) := form s
  binary 5 k ++ (nibble q ++ (nibble x ++ (bits3 a ++ addr i)))

def decode (m : Nat) (w : Bits) : Reg (m+1) :=
  let k := value (w.take 5)
  let v := w.drop 5
  let q := from4 (v.take 4)
  let u := v.drop 4
  let x := from4 (u.take 4)
  let t := u.drop 4
  (pc m (t.drop 3),restore k q x (flags t))

theorem split {n : Nat} (x y : Bits) (e : x.length=n) :
    (x ++ y).take n = x ∧ (x ++ y).drop n = y := by rw [←e];exact ⟨List.take_left,List.drop_left⟩

@[simp] theorem len (i : Fin (m+1)) (s : Phase) : (reg i s).length = 16 + width m := by
  simp [reg,bits3,addr];omega

@[simp] theorem decode_reg (i : Fin (m+1)) (s : Phase) : decode m (reg i s) = (i,s) := by
  have a (k : Nat) (q x : Sym) (b : Stats) (hk : k < 2^5) :
      decode m (binary 5 k ++ (nibble q ++ (nibble x ++ (bits3 b ++ addr i)))) =
        (i,restore k q x b) := by
    unfold decode
    simp only [(split _ _ (binary_len 5 k)).1,(split _ _ (binary_len 5 k)).2,
      (split _ _ (size4 q)).1,(split _ _ (size4 q)).2,
      (split _ _ (size4 x)).1,(split _ _ (size4 x)).2,
      get4,value_binary _ _ hk]
    change (pc m (addr i),restore k q x b) = _
    rw [pc_addr]
  have h : (form s).1 < 2^5 := by cases s <;> simp [form]
  unfold reg
  dsimp only
  rw [a _ _ _ _ h]
  cases s <;> rfl

def action (a : Action (m+1)) : ByteMachine.Result :=
  ⟨a.1,a.2.1,reg a.2.2.1 a.2.2.2⟩
def machine (p : Program (m+1)) : ByteMachine.Machine where
  width := 16+width m
  send := fun w => outgoing (decode m w).2
  react := fun w b => action (tick p (decode m w).1 (decode m w).2 b)

@[simp] theorem sends (p : Program (m+1)) (i : Fin (m+1)) (s : Phase) :
    (machine p).send (reg i s) = outgoing s := by simp [machine]
theorem reacts (p : Program (m+1)) (i : Fin (m+1)) (s : Phase) (d : Bits) :
    (machine p).react (reg i s) d = action (tick p i s d) := by simp [machine]

end Eco
end SerialTag32
