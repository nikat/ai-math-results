import MSSC.GridIndex

/-! Independent prefix and suffix offsets for scalar donor records.
The prefix fixes the donor test when it contains all checked positions. -/
namespace MSSC.RAM.Flow.GridK
open Covering DonorK

variable {n d w : Nat} (F v : Fin n → Bool) (E : Index n)

def outerMask := mask (fun j => F j && bitsOf E j)
def innerMask := mask (fun j => !F j && bitsOf E j)
def joinMask := mask (fun j => if F j then v j else bitsOf E j)

theorem outerMask_bit (j : Fin n) :
    bitsOf (outerMask F E) j = (F j && bitsOf E j) := mask_bit _ _

theorem innerMask_bit (j : Fin n) :
    bitsOf (innerMask F E) j = (!F j && bitsOf E j) := mask_bit _ _

theorem joinMask_bit (j : Fin n) :
    bitsOf (joinMask F v E) j = (if F j then v j else bitsOf E j) := mask_bit _ _

theorem joinMask_eq :
    joinMask F v E = E ↔ ∀ j, F j = true → bitsOf E j = v j := by
  constructor
  · intro eq j hj
    have b := joinMask_bit F v E j
    rwa [eq,ite_eq_left hj] at b
  · intro same
    apply index_ext
    intro j
    change bitsOf (joinMask F v E) j = bitsOf E j
    rw [joinMask_bit]
    split
    · exact (same j ‹_›).symm
    · rfl

theorem joinMask_self : joinMask F (bitsOf E) E = E :=
  (joinMask_eq F (bitsOf E) E).mpr fun _ _ => rfl

theorem joinMask_val :
    (joinMask F v E).val = (mask (fun j => F j && v j)).val + (innerMask F E).val := by
  unfold innerMask joinMask
  rw [Quota.mask_add]
  · apply congrArg Fin.val
    apply congrArg mask
    funext j
    cases F j <;> simp
  · intro j hj
    simp [(Bool.and_eq_true _ _).mp hj |>.1]

theorem val_split : (outerMask F E).val + (innerMask F E).val = E.val := by
  unfold outerMask
  rw [←joinMask_val,joinMask_self]

theorem joinMask_pack {loc : Fin d → Fin w → Option (Fin n)} (all : Ordinary loc F) :
    pack loc (joinMask F v E) = pack loc E := by
  funext i
  unfold pack
  apply congrArg Kron.index
  funext k
  cases h : loc i k with
  | none => rfl
  | some j =>
    have off := (all j).mp ⟨i,k,h⟩
    simp [joinMask_bit,off]

theorem innerMask_pack {loc : Fin d → Fin w → Option (Fin n)} (all : Ordinary loc F) :
    pack loc (innerMask F E) = pack loc E := by
  have eq : innerMask F E = joinMask F (fun _ => false) E := by
    apply index_ext
    intro j
    change bitsOf (innerMask F E) j = bitsOf (joinMask F (fun _ => false) E) j
    rw [innerMask_bit,joinMask_bit]
    cases F j <;> rfl
  rw [eq,joinMask_pack F _ E all]

theorem innerMask_join : innerMask F (joinMask F v E) = innerMask F E := by
  apply index_ext
  intro j
  change bitsOf (innerMask F (joinMask F v E)) j = bitsOf (innerMask F E) j
  rw [innerMask_bit,innerMask_bit,joinMask_bit]
  cases F j <;> rfl

theorem joinMask_inner : joinMask F v (innerMask F E) = joinMask F v E := by
  apply index_ext
  intro j
  change bitsOf (joinMask F v (innerMask F E)) j = bitsOf (joinMask F v E) j
  rw [joinMask_bit,joinMask_bit,innerMask_bit]
  cases F j <;> rfl

theorem joinMask_valid (i : Nat) (p : Bundle.Part n)
    (support : ∀ q ∈ p.plan.checks, ∀ j ∈ q.positions, p.field j = true) :
    (p.stage i).D.valid (joinMask p.field v E) =
      (p.stage i).D.valid (mask (fun j => p.field j && v j)) := by
  rw [Bool.eq_iff_iff,(p.stage i).valid,(p.stage i).valid]
  change Quota.Layer p.plan.checks _ ↔ Quota.Layer p.plan.checks _
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  have eq : q.positions.countP (bitsOf (joinMask p.field v E)) =
      q.positions.countP (bitsOf (mask (fun j => p.field j && v j))) := by
    apply List.countP_congr
    intro j hj
    have right : bitsOf (mask (fun k => p.field k && v k)) j = (p.field j && v j) :=
      mask_bit _ _
    rw [joinMask_bit,right,support q hq j hj]
    simp
  rw [eq]

end MSSC.RAM.Flow.GridK
