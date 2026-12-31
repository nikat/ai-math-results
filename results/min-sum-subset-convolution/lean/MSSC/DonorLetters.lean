import MSSC.DonorLocal
import MSSC.DonorSuffix

/-! Translate the tests of one local tensor letter into statements
in the original coordinates, including the translated address. -/
namespace MSSC.RAM.Flow.DonorK
open Covering Covering.Bundle Mixed ExactFilter

variable {n : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i V : Nat)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits)
open Kron

variable {a b c w d m s r : Nat}
    (P : Inputs (p.stage i).D a b w d m)
    (T : LocalTensor a b c s r) (z : Word c m)
    (slot : Fin m → Fin s → Fin n)

def localCount (u : Fin m) (E : Index n) :=
  (List.finRange s).countP fun j => p.field (slot u j) && bitsOf E (slot u j)

def rightBit (y : Index n) (j : Fin n) := bitsOf y j = bitsOf l.2 j

def leftBit (x : Source (p.stage i).D) (j : Fin n) :=
  bitsOf x.2 j = pivotBit (p.stage i).D (Mask.translate γ x.1) l j

def cutBit (E R : Index n) (j : Fin n) :=
  (bitsOf E j && bitsOf R j) = false ∧ (bitsOf E j || bitsOf R j) = bitsOf l.1 j

structure Letters : Prop where
  first : ∀ x ∈ P.xs, ∀ u j, (T.A (P.A x u)).first j = bitsOf x.2 (slot u j)
  second : ∀ y ∈ P.ys, ∀ u j, (T.B (P.B y u)).second j = bitsOf y (slot u j)
  field : ∀ u j, (T.C (z u)).field j = p.field (slot u j)
  J : ∀ u j, p.field (slot u j) = true → (T.C (z u)).J j = bitsOf l.2 (slot u j)
  row : ∀ u j, p.field (slot u j) = true →
    (T.C (z u)).pivot j = pivotBit (p.stage i).D γ l (slot u j)
  mask : ∀ x ∈ P.xs, ∀ u j, p.field (slot u j) = true →
    (T.A (P.A x u)).mask (T.C (z u)).split j = (p.stage i).D.D x.1 (slot u j)
  full : ∀ u j, p.field (slot u j) = false → bitsOf l.1 (slot u j) = true

def atLetter (x : Source (p.stage i).D) (y : Index n) (u : Fin m) :=
  (T.A (P.A x u)).row = (T.C (z u)).row ∧
  localCount p slot u x.2 = (T.C (z u)).need ∧
  (∀ j, p.field (slot u j) = true → rightBit l y (slot u j)) ∧
  (∀ j, p.field (slot u j) = true → leftBit p i l γ x (slot u j)) ∧
  (∀ j, p.field (slot u j) = false → cutBit l x.2 y (slot u j))

theorem letter_iff (rd : Letters p i l γ P T z slot) (x : Source (p.stage i).D) (hx : x ∈ P.xs)
    (y : Index n) (hy : y ∈ P.ys) (u : Fin m) :
    T.Fits (P.A x u) (P.B y u) (z u) ↔ atLetter p i l γ P T z slot x y u := by
  simp only [LocalTensor.Fits,atLetter,localCount,rd.first x hx,rd.second y hy,rd.field,
    rightBit,leftBit,cutBit]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine and_congr ?_ (and_congr ?_ ?_)
  · apply forall_congr'
    intro j
    apply imp_congr_right
    intro hj
    rw [rd.J u j hj]
  · apply forall_congr'
    intro j
    apply imp_congr_right
    intro hj
    rw [rd.J u j hj,rd.row u j hj,rd.mask x hx u j hj,pivotBit_translate]
  · apply forall_congr'
    intro j
    apply imp_congr_right
    intro hj
    rw [rd.full u j hj]

end MSSC.RAM.Flow.DonorK
