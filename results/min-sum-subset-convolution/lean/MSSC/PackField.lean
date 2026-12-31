import MSSC.BuildLetter
import MSSC.PackCostModels
import MSSC.PackWalshEngine

/-! Transport one fixed binary map along each local split. Coordinates
outside the selected prefix have zero mask. -/
namespace MSSC.Edition2.Binary.Zone
open Mask RAM.Flow.Butterfly RAM.Flow.LetterK Covering

variable (z : Zone) (r : Nat)

theorem local_add (a b : Addr r) :
    z.localMap r (translate a b) = translate (z.localMap r a) (z.localMap r b) := by
  simp only [localMap,n,outer,word4,image,act_full,unravel_offset,map]
  exact Columns.additive _ a b

variable (Z X : List Tint)
def moves (a : Addr r) (i : Fin (splitCover [Z,X]).length)
    (k : Fin (Z.length+X.length)) :=
  (offset (z.localMap r a)).testBit (((splitCover [Z,X]).get i).idxOf k.val)

theorem linear (i : Fin (splitCover [Z,X]).length) :
    LinearMask (fun a => z.moves r Z X a i) := by
  intro a b k
  simp only [moves,z.local_add,xor_offset,Nat.testBit_xor]
  cases (offset (z.localMap r a)).testBit _ <;>
    cases (offset (z.localMap r b)).testBit _ <;> rfl

theorem stationary (length : Z.length = z.n) (a : Addr r)
    (i : Fin (splitCover [Z,X]).length) (k : Fin (Z.length+X.length))
    (out : coverField Z X i k = false) : z.moves r Z X a i k = false := by
  have away : k.val ∉ ((splitCover [Z,X]).get i).take Z.length := by
    simpa only [coverField,decide_eq_false_iff_not] using out
  have le : z.n ≤ ((splitCover [Z,X]).get i).idxOf k.val := by
    rw [←length]
    apply Nat.le_of_not_gt
    intro h
    have u : k.val ∈ (splitCover [Z,X]).get i :=
      (cover_order Z X i).mem_iff.mp (List.mem_range.mpr k.isLt)
    have v := List.idxOf_lt_length_iff.mpr u
    exact away (List.mem_iff_getElem.mpr ⟨_,by rw [List.length_take]; exact Nat.lt_min.mpr ⟨h,v⟩,
      by rw [List.getElem_take,List.getElem_idxOf v]⟩)
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (offset_lt _) (Nat.pow_le_pow_right (by decide) le))

def spec (b : Nat) := coverSpec Z X (2^b) r (Nat.two_pow_pos _) (z.moves r Z X)

end MSSC.Edition2.Binary.Zone
