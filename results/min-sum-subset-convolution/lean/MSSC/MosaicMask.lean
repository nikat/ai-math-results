import MSSC.GridCore

/-! Independently chosen outer and inner coordinates reconstruct a
single index. Packing a suffix only uses its listed coordinates. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering GridK DonorK

variable {n d w : Nat} (F : Fin n → Bool) (E u : Index n)

theorem outer_eq :
    outerMask F E = outerMask F u ↔ ∀ j, F j = true → bitsOf E j = bitsOf u j := by
  constructor
  · intro eq j hj
    have h := congrArg (fun x => bitsOf x j) eq
    simpa only [outerMask_bit,hj,Bool.true_and] using h
  · intro same
    apply index_ext
    intro j
    change bitsOf (outerMask F E) j = bitsOf (outerMask F u) j
    rw [outerMask_bit,outerMask_bit]
    cases hj : F j with
    | false => rfl
    | true => rw [same j hj]

theorem outer_join : outerMask F (joinMask F (bitsOf E) u) = outerMask F E :=
  (outer_eq F _ _).mpr fun j hj => (joinMask_bit F (bitsOf E) u j).trans (ite_eq_left hj)

theorem outer_idem : outerMask F (outerMask F E) = outerMask F E := by
  apply (outer_eq F _ _).mpr
  intro j hj
  rw [outerMask_bit,hj,Bool.true_and]

theorem splice : joinMask F (bitsOf (outerMask F E)) (innerMask F E) = E := by
  rw [joinMask_inner,joinMask_eq]
  exact (outer_eq F _ _).mp (outer_idem F E).symm

theorem pack_outside (F : Fin n → Bool) (loc : Fin d → Fin w → Option (Fin n))
    (off : ∀ i k j, loc i k = some j → F j = false) (E u : Index n) :
    pack loc (joinMask F (bitsOf E) u) = pack loc u := by
  funext i
  unfold pack
  apply congrArg Kron.index
  funext k
  cases h : loc i k with
  | none => rfl
  | some j => simp [joinMask_bit,off i k j h]

end MSSC.RAM.Flow.MosaicK
