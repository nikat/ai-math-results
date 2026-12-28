import SerialTag32.Control

/-! Hexadecimal control words. The first digit also selects the ring. -/
namespace SerialTag32
namespace Control

def digit (r : Bool) (z : Nat) : Mask := fun d =>
  if d = 512 then r
  else if d = 128 then z.testBit 0
  else if d = 32 then z.testBit 1
  else if d = 8 then z.testBit 2
  else if d = 2 then !(z.testBit 3)
  else false

theorem digit_high (r : Bool) (z : Nat) : Above (digit r z) := by
  intro d h
  simp [digit, show d ≠ 512 by omega, show d ≠ 128 by omega, show d ≠ 32 by omega,
    show d ≠ 8 by omega, show d ≠ 2 by omega]

theorem digit_tail (ns : List Nat) : QuietTail (ns.map (digit false)) := by
  intro m mem
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨digit_high _ _,rfl⟩

structure Code where
  initial : Nat
  rest : List Nat
  deriving Repr

def Code.masks (c : Code) := digit true c.initial :: c.rest.map (digit false)

def registers (a : Bool) : Banks :=
  [(128,[true]),(32,if a then [true,true] else [true]),(8,[true]),(2,[true])]

def halfWritten (a : Bool) : Banks :=
  [(128,[a]),(32,if a then [true,true] else [true]),(8,[true]),(2,[true])]

def implements (c : Code) (s : Banks) (x : Bool) (s' : Banks) (y : Bool) : Prop :=
  small c.masks x s = (!(x ^^ y),s')

theorem transfer {c : Code} {s s' : Banks} {x y : Bool}
    (hc : implements c s x s' y) {fr : Banks} (hf : high fr) (v : Bits)
    (hv : Ring.Size (x::v)) :
    play c.masks (pack fr (x::v) s) =
      pack (flip (!(x ^^ y)) fr) (v ++ [y]) s' := by
  have h := word _ _ (digit_high true c.initial) rfl (digit_tail c.rest) hf x v hv s
  dsimp only at h
  change small (digit true c.initial :: c.rest.map (digit false)) x s = _ at hc
  rw [hc] at h
  have e : (x ^^ (!(!(x ^^ y)))) = y := by cases x <;> cases y <;> rfl
  simpa only [Code.masks, e] using h

def wr : Code := ⟨3,[14,11]⟩
def finish : Code := ⟨6,[5,13]⟩
def broadcast : Code := ⟨0,[7,15]⟩
def sizeWord : Code := ⟨7,[13]⟩

theorem writeFirst (a : Bool) :
    implements wr (registers a) false (halfWritten a) a := by cases a <;> rfl

theorem writeEnd (a : Bool) :
    implements finish (halfWritten a) false (registers false) a := by cases a <;> rfl

theorem writeKeep (a : Bool) :
    implements broadcast (halfWritten a) false (registers a) a := by cases a <;> rfl

theorem size_effect (a : Bool) :
    implements sizeWord (registers false) a (registers false) true := by cases a <;> rfl

theorem double_write (a hold : Bool) {fr : Banks} (hf : high fr) (v : Bits)
    (hv : Ring.Size (false::false::v)) :
    play (wr.masks ++ (if hold then broadcast else finish).masks)
      (pack fr (false::false::v) (registers a)) =
      pack fr (v ++ [a,a]) (registers (hold && a)) := by
  have nxt : implements (if hold then broadcast else finish)
      (halfWritten a) false (registers (hold && a)) a := by
    cases hold
    · exact writeEnd a
    · exact writeKeep a
  have len : Ring.Size (false :: (v ++ [a])) := by
    simpa [Ring.Size] using hv
  rw [play_append, transfer (writeFirst a) hf (false::v) hv, List.cons_append,
    transfer nxt (high_flip hf _) _ len, flip_twice, Bool.xor_self, flip_zero,
    List.append_assoc]
  rfl

end Control
end SerialTag32
