import SerialTag32.Aligned

/-! A sparse format for the growing-only universality proof. Each slot
uses its first three bits. Doubling exposes these in the first byte of
the new pair and leaves the second byte available as a hole. -/
namespace SerialTag32
namespace Wide
open Source Growth

abbrev Slot := Option Token
def octet (x y z : Bool) := [x,y,z,false,false,false,false,false]
def tag : Slot → Bits
  | none => octet false false false
  | some (s,b) => octet true s b
def last := octet false true false

theorem tagByte (x : Slot) : Byte (tag x) := by
  rcases x with _ | ⟨s,b⟩ <;> exact ⟨rfl,rfl⟩

theorem tag_ne (x : Slot) : tag x ≠ last := by
  rcases x with _ | ⟨s,b⟩ <;> simp [last,tag,octet]

def encodeSlots : Slots → Bits
  | [] => last
  | x::xs => tag x ++ encodeSlots xs

theorem length_slots (xs : Slots) : (encodeSlots xs).length = 8*(xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [encodeSlots,List.length_append,(tagByte x).1,ih,List.length_cons];omega

def parse : Bits → Slots
  | x::y::z::_::_::_::_::_::v =>
    if x then some (y,z) :: parse v else if y then [] else none :: parse v
  | _ => []

theorem parse_slots (xs : Slots) : parse (encodeSlots xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with _ | ⟨s,b⟩ <;> exact congrArg (_ :: ·) ih

def decode (w : Word) : Option (Bits × Bits) :=
  (observe w).map fun data =>
    let xs := parse (Memory.readStream data)
    (stack false xs,stack true xs)

def symbol (d : Bits) : Option Slot :=
  match d with
  | _::x::_::y::_::z::_::_::_ =>
    if x then some (some (y,z)) else if y then none else some none
  | _ => none

def thin : Slots → Slots
  | [] => []
  | x::xs => x::none::thin xs

theorem thin_stack (xs : Slots) (s : Bool) : stack s (thin xs) = stack s xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with _ | ⟨a,b⟩ <;> simp [thin,stack,ih]

inductive Reads : Bits → Slots → Prop where
  | endPair {d e : Bits} (a : Byte d) (b : Byte e) (hd : symbol d = none) :
      Reads (d ++ e) []
  | next {d v : Bits} {x : Slot} {xs : Slots}
      (a : Byte d) (e : symbol d = some x) (tail : Reads v xs) : Reads (d ++ v) (x::xs)

theorem safe_cons {d v : Bits} (hd : Byte d) (hv : Safe v) : Safe (d ++ v) := by
  intro i hi
  rw [List.length_append,hd.1] at hi
  cases i with
  | zero => rw [List.getElem?_append_left (by rw [hd.1];decide)];exact hd.2
  | succ i =>
    rw [List.getElem?_append_right (by rw [hd.1];omega),hd.1,
      show 8*(i+1)+7-8=8*i+7 by omega]
    exact hv i (by omega)

theorem safe_read {v : Bits} {xs : Slots} (h : Reads v xs) : Safe v := by
  induction h with
  | @endPair d e a b hd =>
    apply safe_cons a
    intro j hj
    have := b.1
    rw [show 8*j+7=7 by omega];exact b.2
  | next a _ _ ih => exact safe_cons a ih

theorem first_byte {v : Bits} {x y z : Bool} {rest : Bits}
    (h : odds v = x::y::z::false::rest) :
    ∃ d w, v = d ++ w ∧ Byte d ∧
      symbol d = (if x then some (some (y,z)) else if y then none else some none) ∧
      odds w = rest := by
  match v with
  | a::b::c::f::g::i::j::l::w =>
    simp only [odds,List.cons.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,q⟩ := h
    exact ⟨[a,b,c,f,g,i,j,false],w,rfl,⟨rfl,rfl⟩,rfl,q⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] |
    [_,_,_,_,_,_] | [_,_,_,_,_,_,_] => simp [odds] at h

theorem pair_bytes {v : Bits} {x y z : Bool} {rest : Bits}
    (h : odds v = octet x y z ++ rest) :
    ∃ d e w, v = d ++ (e ++ w) ∧ Byte d ∧ Byte e ∧
      symbol d = (if x then some (some (y,z)) else if y then none else some none) ∧
      symbol e = some none ∧ odds w = rest := by
  have a : odds v = x :: y :: z :: false :: false :: false :: false :: false :: rest := h
  obtain ⟨d,q,rfl,hd,sd,b⟩ := first_byte a
  obtain ⟨e,w,rfl,he,se,c⟩ := first_byte b
  exact ⟨d,e,w,rfl,hd,he,sd,se,c⟩

theorem recover {xs : Slots} {v : Bits} (h : odds v = encodeSlots xs)
    (len : v.length = 2*(encodeSlots xs).length) : Reads v (thin xs) := by
  induction xs generalizing v with
  | nil =>
    have a : odds v = octet false true false ++ [] := h
    obtain ⟨d,e,w,rfl,hd,he,sd,_,_⟩ := pair_bytes a
    rw [List.length_append,List.length_append,hd.1,he.1,length_slots,List.length_nil] at len
    rw [List.eq_nil_of_length_eq_zero (show w.length=0 by omega),List.append_nil]
    exact .endPair hd he sd
  | cons x xs ih =>
    rw [encodeSlots] at h len
    have aux : ∃ d e w, v = d ++ (e ++ w) ∧ Byte d ∧ Byte e ∧
        symbol d = some x ∧ symbol e = some none ∧ odds w = encodeSlots xs := by
      rcases x with _ | ⟨s,b⟩
      · exact pair_bytes (x := false) (y := false) (z := false) h
      · exact pair_bytes (x := true) (y := s) (z := b) h
    obtain ⟨d,e,w,rfl,hd,he,sd,se,a⟩ := aux
    rw [List.length_append,List.length_append,hd.1,he.1,List.length_append,(tagByte x).1] at len
    exact .next hd sd (.next he se (ih a (by omega)))

end Wide
end SerialTag32
