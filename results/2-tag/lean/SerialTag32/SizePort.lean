import SerialTag32.Exchange

/-! The conditional size instruction. Its mask sequence is independent of
the requested operation. The request is carried by sixteen control bits. -/
namespace SerialTag32
namespace Capacity
open Control

def cycle (m : Mask) (x : Bool) (fr : Banks) : Banks :=
  applyMask m false (selectedEnd m false fr ^^ x) fr

theorem one (m : Mask) {fr : Banks} (hf : high fr) (x : Bool)
    (v : Bits) (hv : Ring.Size (x::v)) :
    play (port m sizeWord) (pack fr (x::v) (registers false)) =
      pack (cycle m x fr) (v ++ [true]) (registers false) := by
  let y := (selectedEnd m false fr ^^ x)
  have h := port_transfer m sizeWord hf x false v hv y true (registers false) rfl (size_effect y)
  have q : leadingQ sizeWord y false = y := by cases y <;> rfl
  dsimp only at h
  rw [q, Bool.xor_true, Bool.not_not, Bool.xor_self, flip_zero] at h
  exact h

def program : List Mask → List Mask
  | [] => []
  | m::ms => port m sizeWord ++ program ms

def applyAll : List Mask → Bits → Banks → Banks
  | m :: ms, x :: xs, fr => applyAll ms xs (cycle m x fr)
  | _, _, fr => fr

theorem run_all (ms : List Mask) (xs : Bits) (h : xs.length = ms.length)
    {fr : Banks} (hf : high fr) (v : Bits) (hv : Ring.Size (xs ++ v)) :
    play (program ms) (pack fr (xs ++ v) (registers false)) =
      pack (applyAll ms xs fr) (v ++ List.replicate ms.length true) (registers false) := by
  induction ms generalizing xs fr v with
  | nil =>
    have he : xs = [] := List.length_eq_zero_iff.mp h
    subst xs; simp [program, play, applyAll]
  | cons m ms ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have sz : Ring.Size (xs ++ (v ++ [true])) := by
        simpa [Ring.Size,Nat.add_assoc] using hv
      have hx : xs.length = ms.length := Nat.succ.inj h
      have hh : high (cycle m x fr) := high_apply _ hf _ _
      rw [List.cons_append, program, play_append, one m hf x (xs ++ v) hv,
        List.append_assoc, ih xs hx hh _ sz, List.append_assoc, applyAll,
        List.length_cons, List.replicate_succ]
      rfl

inductive Request where
  | idle | grow | filterA | filterB
  deriving Repr, DecidableEq

def controls (mode : Request) (t : Bool) : Bits :=
  let g := mode == .grow
  let f := mode == .filterA
  let u := mode == .filterB
  let z := !(t ^^ g ^^ f ^^ u)
  [!(g ^^ u),true,g ^^ f,u,u,true,false,true,u,z,false,false,false,z,u,false]

def frontMask (n : Nat) : Mask := fun d =>
  if d = 2097152 then n.testBit 0
  else if d = 524288 then n.testBit 1
  else if d = 131072 then n.testBit 2
  else if d = 8192 then n.testBit 4
  else false

def masks : List Mask :=
  [0,5,0,20,0,0,16,0,0,0,6,3,5,1,0,0].map frontMask

def layout (t : Bool) (a b : Bits) : Banks :=
  [(2097152,[t]),(524288,[t]),(131072,[t]),(32768,a),(8192,[false]),(2048,b)]

theorem layout_high (t : Bool) (a b : Bits) : high (layout t a b) := by
  intro d v h
  simp [layout] at h
  omega

end Capacity
end SerialTag32
