import MSSC.PanelLinks
import MSSC.PanelLayers

/-! A realized label fixes the front quota and the outer count.
For a right operand agreeing with it, the total population of each
letter then determines its remaining quota. -/
namespace MSSC.RAM.Flow.PanelK
open Covering Covering.Bundle GridK DonorK MosaicK Kron

variable {n m s d w : Nat} (p : Part n) (F : Fin n → Bool) (J : Index n)
    (slot : Fin m → Fin s → Fin n) (loc : Fin d → Fin w → Option (Fin n))
    (l : Join.Label n) (B q tail : Nat) (outer : Quota.Part n)

theorem right_data (ext : ∀ j, F j = true → p.field j = true)
    (cover : ∀ j ∈ outer.positions, F j = true)
    (layer : p.plan.jp = outer :: ⟨coords loc,B⟩ :: (band p slot q ++ rest p slot tail))
    (hl : l ∈ p.keys) (bits : ∀ j, F j = true → bitsOf J j = bitsOf l.2 j) :
    (∀ j, localCount p slot j l.2 = q) ∧
    (∀ y ∈ p.plan.js, ∀ j, tailCount p slot j y = tail) ∧
    (∀ y, (∀ j, p.field j = true → rightBit l y j) →
      (((∀ j, F j = true → bitsOf y j = bitsOf J j) ∧ suffixWeight (pack loc y) = B ∧
        ∀ j, population slot j y = q+tail) ↔ y ∈ p.plan.js)) := by
  have spec := seconds p slot loc B q tail outer layer
  obtain ⟨y₀,mem,agree⟩ := (recipient p l hl).2
  obtain ⟨quota,_,fronts,_⟩ := (spec y₀).mp mem
  have localSize (j : Fin m) : localCount p slot j l.2 = q :=
    (local_eq p slot l y₀ agree j).symm.trans (fronts j)
  refine ⟨localSize,fun y hy => ((spec y).mp hy).2.2.2,?_⟩
  intro y right
  have frontSize (j : Fin m) : localCount p slot j y = q :=
    (local_eq p slot l y right j).trans (localSize j)
  have same (j : Fin n) (hj : F j = true) :=
    outer_eq p F l ext y right j hj
  rw [spec]
  constructor
  · rintro ⟨_,size,total⟩
    refine ⟨?_,size,frontSize,?_⟩
    · refine (count_eq y y₀ outer.positions ?_).trans quota
      intro j hj
      exact (same j (cover j hj)).trans (outer_eq p F l ext y₀ agree j (cover j hj)).symm
    · intro j
      exact Nat.add_left_cancel (by rw [←total j,count_add p slot,frontSize j] :
        q + tailCount p slot j y = q + tail)
  · rintro ⟨_,size,_,tails⟩
    refine ⟨fun j hj => (same j hj).trans (bits j hj).symm,size,?_⟩
    intro j
    rw [count_add p slot,frontSize,tails]

end MSSC.RAM.Flow.PanelK
