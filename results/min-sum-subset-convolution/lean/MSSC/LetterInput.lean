import MSSC.LetterWeight
import MSSC.LetterIndex
import MSSC.MosaicLayout

/-! Decode input letters from their row, mask address and weight-layer
index. The row can be recovered without any assumption on the layer. -/
namespace MSSC.RAM.Flow.LetterK
open Covering DonorK FuseK Kron

variable {s r : Nat} (R t : Nat) (M : Mask.Addr t → Fin r → Fin s → Bool)
    (xs ys : List (Index s))

def left (i : Fin (R*2^t*xs.length)) : LocalA s r :=
  ⟨(leftFin (leftFin i)).val,M (decode t (rightFin (leftFin i))),bitsOf xs[rightFin i]⟩

def right (i : Fin ys.length) : LocalB s :=
  ⟨bitsOf ys[i]⟩

theorem left_eq (digit : Fin R) (a : Mask.Addr t) (pos : 0 < xs.length)
    (x : Index s) (hx : x ∈ xs) :
    left R t M xs (pairFin (pairFin digit (address t a)) (lookup xs pos x)) =
      ⟨digit.val,M a,bitsOf x⟩ := by
  simp only [left,leftFin_pairFin,rightFin_pairFin,decode_address,lookup_get xs pos x hx]

theorem right_eq (pos : 0 < ys.length) (y : Index s) (hy : y ∈ ys) :
    right ys (lookup ys pos y) = ⟨bitsOf y⟩ := by
  rw [right,lookup_get ys pos y hy]

theorem left_row (digit : Fin R) (a : Mask.Addr t) (e : Fin xs.length) :
    (left R t M xs (pairFin (pairFin digit (address t a)) e)).row = digit.val := by
  simp only [left,leftFin_pairFin]

end MSSC.RAM.Flow.LetterK
