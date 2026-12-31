import MSSC.OrbitRoute
import MSSC.OrbitParts
import MSSC.MosaicProjection

/-! Use the computed representatives and the bounded group index in
the data interface of the mixed tensor. -/
namespace MSSC.RAM.Flow.OrbitK
open Covering Covering.Bundle MosaicK GridK Kron DonorK

variable {n m u v b c d w s r : Nat}
variable (p : Part n) (i : Nat) (F : Fin n → Bool) (J : Index n)
    (R : Nat) (pos : 0 < R) (pool : List (Index n))
    (hp : pool ∈ groups F (p.stage i).D J R m)
    (ok : Index n → Bool) (P : Pieces n F J)
    (label : Index n → Mask.Addr (p.stage i).D.bits → Word u m)
    (first : Index n → Word v m) (second : Index n → Word b m)
    (loc : Fin d → Fin w → Option (Fin n))
    (off : ∀ i k j, loc i k = some j → F j = false)

def batchCode : Code n (p.stage i).D.bits m u v b w d :=
  code F (p.stage i).D J pool ok
    (fun B hB => rows_outer F _ J B (group_sub F _ J R m pool hp hB))
    (pool_nodup _ _ (rows_nodup F _ J) pool hp) P label first second loc off

variable (T : LocalTensor (u*v) b c s r)
    (encoding : ∀ B ∈ pool, ∀ α E j,
      (T.A (pairFin (label B α j) (first E j))).row = tag R m pool B j)

include pos encoding in
theorem batch_rows :
    Rows p i (batchCode p i F J R pool hp ok P label first second loc off)
      T J pool (tag R m pool) (fun E => ok E = true) :=
  code_rows p i F J pool ok _ _ P label first second loc off T _
    (tag_uniq _ _ _ (pool_size _ _ (Nat.pow_pos pos) pool hp)) encoding

local notation "U" => batchCode p i F J R pool hp ok P label first second loc off

variable (slot : Fin m → Fin s → Fin n) (l : Join.Label n)
    (A B : Nat) (tail : Fin m → Nat) (z : Word c m)

include pos encoding in
theorem batch_query
    (right : ∀ j, F j = true → bitsOf J j = bitsOf l.2 j)
    (mem : base F (p.stage i).D (shiftFor F (p.stage i).D J l) l ∈ pool)
    (row : ∀ j, (T.C (z j)).row = tag R m pool (base F (p.stage i).D (shiftFor F (p.stage i).D J l) l) j)
    (field : ∀ j a, (T.C (z j)).field a = p.field (slot j a))
    (jbits : ∀ j a, p.field (slot j a) = true → (T.C (z j)).J a = bitsOf l.2 (slot j a))
    (piv : ∀ j a, p.field (slot j a) = true →
      (T.C (z j)).pivot a = pivotBit (p.stage i).D (shiftFor F (p.stage i).D J l) l (slot j a))
    (full : ∀ j a, p.field (slot j a) = false → bitsOf l.1 (slot j a) = true)
    (size : suffixWeight (pack loc l.1) = A+B)
    (geo : Geometry p i U slot) (alpha : Alphabet p i U T slot z)
    (layers : Layers p i U T slot l z (fun E => ok E = true) A B tail) :
    Query U T slot A B p i l z :=
  ⟨rfl,(shiftFor F (p.stage i).D J l),J,pool,tag R m pool,(fun E => ok E = true),tail,geo,
    batch_rows p i F J R pos pool hp ok P label first second loc off T encoding,
    ⟨right,mem,row,field,jbits,piv,full,size⟩,alpha,layers⟩

end MSSC.RAM.Flow.OrbitK
