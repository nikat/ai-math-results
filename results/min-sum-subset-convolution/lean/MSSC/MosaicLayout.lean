import MSSC.MosaicCount
import MSSC.MosaicPivot
import MSSC.MosaicWeights

/-! Conditions on the three separate input lists and the local
alphabet. The lists need no access to a pair of input values. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering Covering.Bundle GridK Kron FuseK DonorK

variable {n m t u v b c s r d w : Nat}

variable {K L β k q H W V i a x y z : Nat} {f g h : Table n} {ρ : Roles} {st : Mem}

variable (p : Part n) (i : Nat) (C : Code n (p.stage i).D.bits m u v b w d)
    (T : LocalTensor (u*v) b c s r) (slot : Fin m → Fin s → Fin n)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits) (z : Word c m)

variable (J : Index n) (pool : List (Index n)) (tag : Index n → Fin m → Nat)
    (guard : Index n → Prop) (A B : Nat) (tail : Fin m → Nat)

structure Geometry : Prop where
  outer : ∀ j, C.parts.field j = true → p.field j = true
  localOff : ∀ j a, C.parts.field (slot j a) = false
  off : ∀ a k j, C.loc a k = some j → p.field j = false
  cover : ∀ j, C.parts.field j = true ∨ (∃ a k, C.loc a k = some j) ∨ (∃ i a, slot i a = j)

structure Rows : Prop where
  exact : ∀ a, a ∈ C.parts.heads ↔ outerMask C.parts.field a.2 = a.2 ∧
    guard a.2 ∧ recover C.parts.field (p.stage i).D J a ∈ pool
  uniq : ∀ a ∈ pool, ∀ b ∈ pool, (∀ j, tag a j = tag b j) → a = b
  code : ∀ a ∈ C.parts.heads, ∀ E ∈ C.parts.tails, ∀ j,
    (T.A (pairFin (C.tag a j) (C.first E j))).row =
      tag (recover C.parts.field (p.stage i).D J a) j
  right : ∀ y ∈ C.parts.right, ∀ j, C.parts.field j = true → bitsOf y j = bitsOf J j

structure Output : Prop where
  jbits : ∀ j, C.parts.field j = true → bitsOf J j = bitsOf l.2 j
  mem : base C.parts.field (p.stage i).D γ l ∈ pool
  code : ∀ j, (T.C (z j)).row = tag (base C.parts.field (p.stage i).D γ l) j
  field : ∀ j a, (T.C (z j)).field a = p.field (slot j a)
  second : ∀ j a, p.field (slot j a) = true → (T.C (z j)).J a = bitsOf l.2 (slot j a)
  pivot : ∀ j a, p.field (slot j a) = true →
    (T.C (z j)).pivot a = pivotBit (p.stage i).D γ l (slot j a)
  full : ∀ j a, p.field (slot j a) = false → bitsOf l.1 (slot j a) = true
  size : suffixWeight (pack C.loc l.1) = A+B

structure Alphabet : Prop where
  first : ∀ a ∈ C.parts.heads, ∀ E ∈ C.parts.tails, ∀ j k,
    (T.A (pairFin (C.tag a j) (C.first E j))).first k = bitsOf E (slot j k)
  second : ∀ E ∈ C.parts.right, ∀ j k, (T.B (C.second E j)).second k = bitsOf E (slot j k)
  mask : ∀ a ∈ C.parts.heads, ∀ E ∈ C.parts.tails, ∀ j k, p.field (slot j k) = true →
    (T.A (pairFin (C.tag a j) (C.first E j))).mask (T.C (z j)).split k =
      (p.stage i).D.D a.1 (slot j k)

structure Layers : Prop where
  donor : ∀ E, (p.stage i).D.valid E = true ↔ guard (outerMask C.parts.field E) ∧
      ∀ j, localCount p slot j E = (T.C (z j)).need
  tailBits : ∀ E, E ∈ C.parts.tails ↔ innerMask C.parts.field E = E ∧
    suffixWeight (pack C.loc E) = A ∧ ∀ j, population slot j E =
      (T.C (z j)).need + (capacity p slot j - tail j)
  membership : ∀ y, (∀ j, p.field j = true → rightBit l y j) →
    (y ∈ C.parts.right ↔ y ∈ p.plan.js)
  rightSize : ∀ y ∈ C.parts.right, suffixWeight (pack C.loc y) = B
  quota : ∀ y ∈ p.plan.js, ∀ j, tailCount p slot j y = tail j

end MSSC.RAM.Flow.MosaicK
