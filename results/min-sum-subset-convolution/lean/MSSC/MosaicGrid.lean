import MSSC.GridCore

/-! Offsets for the two axes of a mixed input table. The zero words
exist in the alphabets even when neither list contains a zero record.
Subtracting the padded origin once permits arbitrary padding letters. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering GridK Kron FuseK

variable {α δ : Type} {u v m K w : Nat} (hK : 0 < K) (a₀ : Fin (u*v))

private def zeroX : Word u m :=
  fun _ => ⟨0,Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt a₀.isLt)⟩

private def zeroY : Word v m :=
  fun _ => ⟨0,Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt a₀.isLt)⟩

private def zeroSuffix (w : Nat) : Word (2^w) (m/K+1) :=
  fun _ => ⟨0,Nat.pow_pos (by decide : 0 < 2)⟩

private def packedRow (x : Word u m) (y : Word v m) (s : Word (2^w) (m/K+1)) : Nat :=
  (index (encode (bundle hK a₀ (b:=w) (n:=m)
    (fun t => pairFin (x t) (y t),s,0,1))).1).val

def leftOf (w : Nat) (X : α → Word u m) (lx : α → Nat) (a : α) : Nat × Nat :=
  (packedRow hK a₀ (X a) (zeroY a₀) (zeroSuffix w) -
    packedRow hK a₀ (zeroX a₀ (m:=m)) (zeroY a₀) (zeroSuffix w),lx a)

def rightOf (Y : δ → Word v m) (suffix : δ → Word (2^w) (m/K+1))
    (ly : δ → Nat) (b : δ) : Nat × Nat :=
  (packedRow hK a₀ (zeroX a₀) (Y b) (suffix b),ly b)

theorem separated (X : α → Word u m) (Y : δ → Word v m)
    (suffix : δ → Word (2^w) (m/K+1)) (value : α → δ → Int)
    (lx : α → Nat) (ly : δ → Nat) (a : α) (b : δ) :
    (index (encode (bundle hK a₀
      (pairRaw (k:=K) X Y suffix value (fun _ _ => 1) a b))).1).val =
      (leftOf hK a₀ w X lx a).1 + (rightOf hK a₀ Y suffix ly b).1 := by
  exact pairRaw_separate (b:=w) (n:=m) hK false false
    (fun i => if i then X a else zeroX a₀)
    (fun j => if j then Y b else zeroY a₀) a₀
    (fun j => if j then suffix b else zeroSuffix w)
    (fun _ _ => value a b) (fun _ _ => 1) (fun _ => rfl) true true

end MSSC.RAM.Flow.MosaicK
