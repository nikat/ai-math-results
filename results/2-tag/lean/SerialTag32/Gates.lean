import SerialTag32.Digits

/-! The 32 words of Table 3. Each equality is checked by kernel reduction.
The general transfer lemma connects every row to arbitrary ring lengths. -/
namespace SerialTag32
namespace Control

def keep : Nat → Code
  | 0 => ⟨0,[1,2,5,6,15]⟩
  | 1 => ⟨0,[0,7,12,3,5,6,5,13]⟩
  | 2 => ⟨0,[7,12,3,5,6,5,13]⟩
  | 3 => ⟨0,[1,3,0,13,5,0,11]⟩
  | 4 => ⟨0,[2,4,7,5,13]⟩
  | 5 => ⟨0,[0,7,6,0,2,5,6,7,0]⟩
  | 6 => ⟨0,[3,0,5,12,5,12]⟩
  | 7 => ⟨0,[2,0,7,7,0,5,5,13]⟩
  | 8 => ⟨0,[13,0,6,5,13]⟩
  | 9 => ⟨0,[0,3,0,5,12,5,12]⟩
  | 10 => ⟨0,[7,6,0,2,5,6,7,0]⟩
  | 11 => ⟨0,[2,7,12,2,0,13,5,12]⟩
  | 12 => ⟨0,[1,0,14]⟩
  | 13 => ⟨0,[0,7,7,6,0,5,12]⟩
  | 14 => ⟨0,[7,7,6,0,5,12]⟩
  | 15 => ⟨0,[1,2,11,5,5,13]⟩
  | _ => wr

def drop : Nat → Code
  | 0 => ⟨7,[6,5,13]⟩
  | 1 => ⟨1,[1,2,0,6,0,5,5,13]⟩
  | 2 => ⟨1,[0,6,12,3,5,6,5,13]⟩
  | 3 => ⟨7,[5,6,12,5,14]⟩
  | 4 => ⟨3,[4,6,5,13]⟩
  | 5 => ⟨1,[5,12,2,5,6,6,7,15]⟩
  | 6 => ⟨1,[0,2,5,7,5,13]⟩
  | 7 => ⟨1,[3,7,12,2,0,13,5,12]⟩
  | 8 => ⟨1,[3,4,7,5,13]⟩
  | 9 => ⟨1,[3,5,6,0,1,9]⟩
  | 10 => ⟨1,[4,12,2,5,6,6,7,0]⟩
  | 11 => ⟨1,[2,0,6,7,0,5,5,13]⟩
  | 12 => ⟨3,[6,5,13]⟩
  | 13 => ⟨1,[3,5,4,7,6,15]⟩
  | 14 => ⟨1,[0,2,5,7,6,14]⟩
  | 15 => ⟨7,[6,15,5,12]⟩
  | _ => wr

def evalBit (j : Nat) (a x : Bool) : Bool :=
  j.testBit (2 * a.toNat + x.toNat)

def gate (retain : Bool) (j : Nat) : Code := if retain then keep j else drop j

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
theorem truth (retain a x : Bool) (j : Nat) (hj : j < 16) :
    implements (gate retain j) (registers a) x
      (registers (evalBit j a x)) (retain && x) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases retain <;> cases a <;> cases x <;> rfl

theorem run_gate (retain a x : Bool) (j : Nat) (hj : j < 16)
    {fr : Banks} (hf : high fr) (v : Bits) (hv : Ring.Size (x::v)) :
    play (gate retain j).masks (pack fr (x::v) (registers a)) =
      pack (flip (!(x ^^ (retain && x))) fr) (v ++ [retain && x])
        (registers (evalBit j a x)) :=
  transfer (truth retain a x j hj) hf v hv

theorem nor (a x : Bool) : evalBit 1 a x = (!(a || x)) := by cases a <;> cases x <;> rfl
theorem load (a x : Bool) : evalBit 10 a x = x := by cases a <;> cases x <;> rfl
theorem exclusive (a x : Bool) : evalBit 6 a x = (a ^^ x) := by cases a <;> cases x <;> rfl
theorem preserve (a x : Bool) : evalBit 12 a x = a := by cases a <;> cases x <;> rfl

end Control
end SerialTag32
