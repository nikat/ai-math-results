import MSSC.LetterTensor

/-! Input letters read the prescribed slots of a full index.
The fixed weight places each local view in its enumerated alphabet. -/
namespace MSSC.RAM.Flow.LetterK.Spec
open Covering Kron MosaicK

variable {n m s r : Nat} (L : Spec s r) (slot : Fin m → Fin s → Fin n) (E : Index n)

def view (j : Fin m) := mask fun k => bitsOf E (slot j k)

theorem view_bits (j : Fin m) :
    bitsOf (view slot E j) = fun k => bitsOf E (slot j k) :=
  funext fun _ => mask_bit _ _

theorem view_weight (j : Fin m) :
    OrbitK.wt (bitsOf (view slot E j)) = population slot j E := by
  rw [view_bits]
  rfl

theorem view_mem (j : Fin m) {q : Nat} (h : population slot j E = q) :
    view slot E j ∈ slice q (fun _ => true) :=
  (mem_slice ..).mpr ⟨fun _ _ => rfl,(view_weight slot E j).trans h⟩

def first (j : Fin m) := lookup L.xs L.xs_pos (view slot E j)
def second (j : Fin m) := lookup L.ys L.ys_pos (view slot E j)

theorem first_eq (j : Fin m) (hx : population slot j E = L.x)
    (digit : Fin L.R) (a : Mask.Addr L.t) :
    L.T.A (pairFin (pairFin digit (address L.t a)) (L.first slot E j)) =
      ⟨digit.val,L.action a,fun k => bitsOf E (slot j k)⟩ := by
  have mem : view slot E j ∈ L.xs := view_mem slot E j hx
  simpa only [T,first,view_bits] using
    left_eq L.R L.t L.action L.xs digit a L.xs_pos (view slot E j) mem

theorem second_eq (j : Fin m) (hy : population slot j E = L.y) :
    L.T.B (L.second slot E j) = ⟨fun k => bitsOf E (slot j k)⟩ := by
  have mem : view slot E j ∈ L.ys := view_mem slot E j hy
  simpa only [T,second,view_bits] using right_eq L.ys L.ys_pos (view slot E j) mem

end MSSC.RAM.Flow.LetterK.Spec
