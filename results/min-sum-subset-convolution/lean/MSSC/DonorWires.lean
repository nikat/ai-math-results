import MSSC.DonorLetters

/-! Combine local prefix checks and two kinds of suffix. Coverage
is pointwise, so a proof need not invert the coordinate numbering. -/
namespace MSSC.RAM.Flow.DonorK
open Covering Covering.Bundle Mixed ExactFilter

variable {n : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i V : Nat)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits)
open Kron

variable {a b c w d m s r : Nat}
    (P : Inputs (p.stage i).D a b w d m)
    (T : LocalTensor a b c s r) (z : Word c m)
    (slot : Fin m → Fin s → Fin n)

variable (loc : Fin d → Fin w → Option (Fin n)) (outer : Fin n → Bool)

structure Wiring : Prop where
  letters : Letters p i l γ P T z slot
  outerOn : ∀ j, outer j = true → p.field j = true
  off : ∀ u k j, loc u k = some j → p.field j = false
  cover : ∀ j, outer j = true ∨ (∃ u k, loc u k = some j) ∨ (∃ u k, slot u k = j)
  U : ∀ x ∈ P.xs, P.U x = pack loc x.2
  W : ∀ y ∈ P.ys, P.W y = pack loc y
  right : ∀ y ∈ P.ys, ∀ j, outer j = true → rightBit l y j
  rows : ∀ x ∈ P.xs, (∀ u, (T.A (P.A x u)).row = (T.C (z u)).row) ↔
    (∀ j, outer j = true → leftBit p i l γ x j)
  checks : ∀ x ∈ P.xs, (p.stage i).D.valid x.2 = true ↔
    (∀ u, localCount p slot u x.2 = (T.C (z u)).need)
  layers : ∀ y ∈ P.ys, (∀ j, p.field j = true → rightBit l y j) → y ∈ p.plan.js

variable (rd : Wiring p i l γ P T z slot loc outer)
include rd

theorem wiring_iff (x : Source (p.stage i).D) (hx : x ∈ P.xs)
    (y : Index n) (hy : y ∈ P.ys) :
    Matches p i l γ x y ↔
      suffixDisjoint (P.U x) (P.W y) (pack loc l.1) ∧
        ∀ u, T.Fits (P.A x u) (P.B y u) (z u) := by
  rw [rd.U x hx,rd.W y hy,pack_iff]
  simp only [letter_iff p i l γ P T z slot rd.letters x hx y hy]
  constructor
  · rintro ⟨ok,_,right,left,cut⟩
    have rows := (rd.rows x hx).mpr (fun j hj => left j (rd.outerOn j hj))
    have count := (rd.checks x hx).mp ok
    refine ⟨?_,fun u => ⟨rows u,count u,fun _ h => right _ h,fun _ h => left _ h,
      fun _ h => cut _ h⟩⟩
    rintro j ⟨u,k,eq⟩
    exact cut j (rd.off u k j eq)
  · rintro ⟨suffix,fits⟩
    have row := (rd.rows x hx).mp (fun u => (fits u).1)
    have on (j : Fin n) (hj : p.field j = true) :
        rightBit l y j ∧ leftBit p i l γ x j := by
      rcases rd.cover j with h|⟨u,k,e⟩|⟨u,k,rfl⟩
      · exact ⟨rd.right y hy j h,row j h⟩
      · exact Bool.noConfusion (hj.symm.trans (rd.off u k j e))
      · exact ⟨(fits u).2.2.1 k hj,(fits u).2.2.2.1 k hj⟩
    have right := fun j hj => (on j hj).1
    refine ⟨(rd.checks x hx).mpr (fun u => (fits u).2.1),rd.layers y hy right,right,
      fun j hj => (on j hj).2,?_⟩
    intro j hj
    rcases rd.cover j with h|h|⟨u,k,rfl⟩
    · exact Bool.noConfusion (hj.symm.trans (rd.outerOn j h))
    · exact suffix j h
    · exact (fits u).2.2.2.2 k hj

theorem wired
    (inputs : ∀ x y, Matches p i l γ x y → x ∈ P.xs ∧ y ∈ P.ys) :
    Realizes p i l γ P T.tensor z (pack loc l.1) :=
  T.realizes z p i l γ P _ inputs (wiring_iff p i l γ P T z slot loc outer rd)

theorem wired_query (hl : l ∈ p.plan.cellKeys p.field)
    (inputs : ∀ x y, Matches p i l γ x y → x ∈ P.xs ∧ y ∈ P.ys) :
    query p β k f g h i V l P T.tensor z (pack loc l.1) =
      ↑(denseCount p β k f g h i V l) :=
  query_eq p β k f g h i V l γ _ _ _ _ hl (wired p i l γ P T z slot loc outer rd inputs)

end MSSC.RAM.Flow.DonorK
