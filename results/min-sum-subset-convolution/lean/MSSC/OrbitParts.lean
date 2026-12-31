import MSSC.OrbitHeads

/-! Combine the shifted heads with independent tails and a right list
whose outer coordinates agree with the fixed right prefix. -/
namespace MSSC.RAM.Flow.OrbitK
open Covering Covering.Bundle MosaicK GridK Kron DonorK

structure Pieces (n : Nat) (F : Fin n → Bool) (J : Index n) where
  tails : List (Index n)
  right : List (Index n)
  tn : tails.Nodup
  rn : right.Nodup
  inner : ∀ E ∈ tails, innerMask F E = E
  agree : ∀ y ∈ right, ∀ j, F j = true → bitsOf y j = bitsOf J j

variable {n m u v b c d w s r : Nat}

section
variable (F : Fin n → Bool) (D : MapSpec n) (J : Index n)
    (pool : List (Index n)) (ok : Index n → Bool)
    (outer : ∀ B ∈ pool, outerMask F B = B) (nd : pool.Nodup) (P : Pieces n F J)

def parts : Parts n D.bits where
  field := F
  heads := heads F D J pool ok
  tails := P.tails
  right := P.right
  hn := heads_nodup F D J pool ok outer nd
  tn := P.tn
  rn := P.rn
  outer := fun a ha => ((heads_exact F D J pool ok outer a).mp ha).1
  inner := P.inner

def code (label : Index n → Mask.Addr D.bits → Word u m)
    (first : Index n → Word v m) (second : Index n → Word b m)
    (loc : Fin d → Fin w → Option (Fin n))
    (off : ∀ i k j, loc i k = some j → F j = false) : Code n D.bits m u v b w d where
  parts := parts F D J pool ok outer nd P
  tag := fun a => label (MosaicK.recover F D J a) a.1
  first := first
  second := second
  loc := loc
  off := off

end

theorem code_rows (p : Part n) (i : Nat) (F : Fin n → Bool) (J : Index n)
    (pool : List (Index n)) (ok : Index n → Bool)
    (outer : ∀ B ∈ pool, outerMask F B = B) (nd : pool.Nodup) (P : Pieces n F J)
    (label : Index n → Mask.Addr (p.stage i).D.bits → Word u m)
    (first : Index n → Word v m) (second : Index n → Word b m)
    (loc : Fin d → Fin w → Option (Fin n))
    (off : ∀ i k j, loc i k = some j → F j = false)
    (T : LocalTensor (u*v) b c s r) (tag : Index n → Fin m → Nat)
    (uniq : ∀ a ∈ pool, ∀ b ∈ pool, (∀ j, tag a j = tag b j) → a = b)
    (encoding : ∀ B ∈ pool, ∀ α E j, (T.A (pairFin (label B α j) (first E j))).row = tag B j) :
    Rows p i (code F (p.stage i).D J pool ok outer nd P label first second loc off)
      T J pool tag (fun E => ok E = true) := by
  have exact := heads_exact F (p.stage i).D J pool ok outer
  refine ⟨exact,uniq,?_,P.agree⟩
  intro a ha E _ j
  exact encoding _ ((exact a).mp ha).2.2 a.1 E j

end MSSC.RAM.Flow.OrbitK
