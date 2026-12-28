import Std

/-!
The short-identity obstruction, for any set of propositional variables.
The small tables below are certificates. Lean checks closure, induction on
syntax and separation. No enumeration result from Python is assumed.
-/
namespace HartBasis.Hexagon

/-- Elements in order 0, p, q, ¬q, ¬p, 1. -/
abbrev H := Fin 6

def meet (i j : H) : H :=
  if i = 5 ∨ j = 5 ∨ (i < 3 ↔ j < 3) then min i j else 0

def neg (i : H) : H := 5 - i

theorem structureLaws :
    (∀ x : H, meet x 5 = x) ∧ (∀ x y, meet x y = meet y x) ∧
    (∀ x y z, meet (meet x y) z = meet x (meet y z)) := by decide +kernel

inductive T (α : Type) where
  | one
  | var (x : α)
  | and (a b : T α)
  | not (a : T α)

variable {α : Type}

def lits : T α → Nat
  | .one => 0
  | .var _ => 1
  | .and x y => lits x + lits y
  | .not x => lits x

def negs : T α → Nat
  | .one | .var _ => 0
  | .and x y => negs x + negs y
  | .not x => negs x + 1

def size (x : T α) := lits x + negs x

def bv (f : α → Bool) : T α → Bool
  | .one => true
  | .var x => f x
  | .and a b => bv f a && bv f b
  | .not a => !(bv f a)

def hv (v : α → H) : T α → H
  | .one => 5
  | .var x => v x
  | .and a b => meet (hv v a) (hv v b)
  | .not a => neg (hv v a)

/-- Four Boolean observations and one value in the hexagon. -/
structure Sig where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  h : H
  deriving DecidableEq

def bits (m : Nat) (v : H) : Sig :=
  ⟨m.testBit 0, m.testBit 1, m.testBit 2, m.testBit 3, v⟩

def obs (x : H) : Sig :=
  bits (match x.val with
    | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 10 | 4 => 12 | _ => 15) x

def record (v : α → H) (t : T α) : Sig :=
  ⟨bv (fun i => (obs (v i)).a) t, bv (fun i => (obs (v i)).b) t,
   bv (fun i => (obs (v i)).c) t, bv (fun i => (obs (v i)).d) t, hv v t⟩

def inv (x : Sig) : Sig := ⟨!x.a, !x.b, !x.c, !x.d, neg x.h⟩

def mul (x y : Sig) : Sig :=
  ⟨x.a && y.a, x.b && y.b, x.c && y.c, x.d && y.d, meet x.h y.h⟩

-- Cumulative lists indexed by the number of variable occurrences.
def bucket : Nat → List Sig
  | 0 => [bits 0 0, bits 15 5]
  | 1 => bucket 0 ++ [bits 3 1, bits 5 2, bits 10 3, bits 12 4]
  | 2 => bucket 1 ++ [bits 1 1, bits 2 0, bits 4 0, bits 7 2,
                      bits 8 3, bits 11 5, bits 13 5, bits 14 4]
  | 3 => bucket 2 ++ [bits 1 2, bits 7 1, bits 8 4, bits 14 3]
  | 4 => bucket 3 ++ [bits 3 2, bits 5 1, bits 6 0, bits 9 5, bits 10 4, bits 12 3]
  | _ => []

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem closedInv : ∀ i : Fin 5, ∀ x ∈ bucket i.val, inv x ∈ bucket i.val := by
  decide +kernel

theorem closedMul : ∀ i j : Fin 5, i.val + j.val ≤ 4 →
    ∀ x ∈ bucket i.val, ∀ y ∈ bucket j.val, mul x y ∈ bucket (i.val + j.val) := by
  decide +kernel

def sameBits (x y : Sig) : Prop := x.a = y.a ∧ x.b = y.b ∧ x.c = y.c ∧ x.d = y.d

instance (x y : Sig) : Decidable (sameBits x y) := by unfold sameBits; infer_instance

theorem separate : ∀ i j : Fin 5, i.val + j.val ≤ 4 →
    ∀ x ∈ bucket i.val, ∀ y ∈ bucket j.val,
      sameBits x y → x.h = y.h := by
  decide +kernel

theorem covered (v : α → H) (t : T α) (h : lits t ≤ 4) :
    record v t ∈ bucket (lits t) := by
  induction t with
  | one => exact (show bits 15 5 ∈ bucket 0 by decide +kernel)
  | var i => exact (show ∀ x : H, obs x ∈ bucket 1 by decide +kernel) (v i)
  | not x ih => exact closedInv ⟨lits x, by simp [lits] at h; omega⟩ _ (ih h)
  | and x y ih jh =>
    change lits x + lits y ≤ 4 at h
    exact closedMul ⟨lits x, by omega⟩ ⟨lits y, by omega⟩ h _
      (ih (by omega)) _ (jh (by omega))

theorem four (x y : T α) (valid : ∀ f, bv f x = bv f y)
    (small : lits x + lits y ≤ 4) (v : α → H) : hv v x = hv v y :=
  separate ⟨lits x, by omega⟩ ⟨lits y, by omega⟩ small
    (record v x) (covered v x (by omega)) (record v y) (covered v y (by omega))
    ⟨valid _, valid _, valid _, valid _⟩

def test (z x : H) : Bool := decide (meet z x = z)

theorem testMeet : ∀ z x y, test z (meet x y) = (test z x && test z y) := by decide +kernel

theorem positive (z : H) (v : α → H) (x : T α) (h : negs x = 0) :
    test z (hv v x) = bv (test z ∘ v) x := by
  induction x with
  | one => exact (show ∀ w, test w 5 = true by decide +kernel) z
  | var => rfl
  | not => simp [negs] at h
  | and a b ih jh =>
    simp only [negs, Nat.add_eq_zero_iff] at h
    rw [hv, bv, testMeet, ih h.1, jh h.2]

theorem allTrue (x : T α) (h : negs x ≤ 1) :
    bv (fun _ => true) x = decide (negs x = 0) := by
  induction x with
  | one | var => rfl
  | not x ih =>
    simp only [negs] at h
    have hx : negs x = 0 := by omega
    simp [bv, negs, ih (by omega), hx]
  | and x y ih jh =>
    simp only [negs] at h
    simp [bv, negs, ih (by omega), jh (by omega)]

/-- All true propositional equations of total size at most six hold in O6. -/
theorem short (x y : T α) (valid : ∀ f, bv f x = bv f y)
    (small : size x + size y ≤ 6) (v : α → H) : hv v x = hv v y := by
  unfold size at small
  by_cases low : negs x + negs y ≤ 1
  · have same := valid (fun _ => true)
    rw [allTrue x (by omega), allTrue y (by omega)] at same
    have iff0 : negs x = 0 ↔ negs y = 0 := by simpa using same
    have detect : ∀ a b : H, (∀ z, test z a = test z b) → a = b := by decide +kernel
    apply detect
    intro z
    rw [positive z v x (by omega), positive z v y (by omega), valid]
  · exact four x y valid (by omega) v

theorem witness : meet 2 (neg (meet 2 (neg 1))) ≠ meet 2 1 := by decide

end HartBasis.Hexagon
