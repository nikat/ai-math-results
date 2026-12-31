import MSSC.MosaicCode

/-! A labelled block is full on its suffix. The right suffix quota
therefore determines the number of left positions outside the prefix. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering Covering.Bundle GridK Kron FuseK DonorK

variable {n m t u v b c s r d w : Nat}

variable {K L β k q H W V i a x y z : Nat} {f g h : Table n} {ρ : Roles} {st : Mem}

variable (p : Part n) (i : Nat) (C : Code n (p.stage i).D.bits m u v b w d)
    (T : LocalTensor (u*v) b c s r) (slot : Fin m → Fin s → Fin n)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits) (z : Word c m)

def population (j : Fin m) (E : Index n) :=
  (List.finRange s).countP fun a => bitsOf E (slot j a)

def tailCount (j : Fin m) (E : Index n) :=
  (List.finRange s).countP fun a => !p.field (slot j a) && bitsOf E (slot j a)

def capacity (j : Fin m) := (List.finRange s).countP fun a => !p.field (slot j a)

theorem count_add (j : Fin m) (E : Index n) :
    population slot j E = localCount p slot j E + tailCount p slot j E := by
  unfold population localCount tailCount
  induction List.finRange s with
  | nil => rfl
  | cons a as ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons,ih]
    cases p.field (slot j a) <;> cases bitsOf E (slot j a) <;> simp <;> omega

theorem count_inner (j : Fin m) (E : Index n)
    (off : ∀ a, C.parts.field (slot j a) = false) :
    population slot j (innerMask C.parts.field E) = population slot j E := by
  apply List.countP_congr
  intro a _
  simp [innerMask_bit,off]

theorem count_full {x : Source (p.stage i).D} {y : Index n} (j : Fin m)
    (hit : Matches p i l γ x y)
    (full : ∀ a, p.field (slot j a) = false → bitsOf l.1 (slot j a) = true) :
    tailCount p slot j x.2 + tailCount p slot j y = capacity p slot j := by
  unfold tailCount capacity
  induction List.finRange s with
  | nil => rfl
  | cons a as ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons]
    cases f : p.field (slot j a) with
    | true => simpa using ih
    | false =>
      obtain ⟨disjoint,union⟩ := hit.2.2.2.2 _ f
      rw [full _ f] at union
      cases e : bitsOf x.2 (slot j a) <;> cases g : bitsOf y (slot j a) <;>
        simp [e,g] at disjoint union ⊢ <;> omega

end MSSC.RAM.Flow.MosaicK
