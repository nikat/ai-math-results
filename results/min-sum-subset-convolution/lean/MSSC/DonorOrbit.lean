import MSSC.BundlePart

/-! A translated mask orbit has a common prefix for all recipients
in a cell. On the remaining coordinates the two operands partition
the target. -/
namespace MSSC.RAM.Flow.DonorK
open Covering Covering.Join Mixed

variable {n : Nat} (D : MapSpec n) (T R : Index n) (γ α : Mask.Addr D.bits)

def pivot := D.first (other T R) R γ

theorem first_pivot :
    D.first (pivot D T R γ) R α = D.first (other T R) R (Mask.translate γ α) := by
  have bits (v : Fin n → Bool) : bitsOf (mask v) = v := funext (mask_bit v)
  unfold pivot MapSpec.first
  rw [bits, Mask.shift_comp D.D D.linear]

theorem pivot_reindex (score : Index n → Int) :
    Mask.addressSum D.bits (fun a => score (D.first (pivot D T R γ) R a)) =
      Mask.addressSum D.bits (fun a => score (D.first (other T R) R a)) := by
  simp only [first_pivot]
  exact Mask.addressSum_translate _ γ (fun a => score (D.first (other T R) R a))

/-- This bit depends only on a cell label and the mask address. -/
def pivotBit (l : Label n) (j : Fin n) :=
  Mask.shiftBit (bitsOf l.1 j && !bitsOf l.2 j) (bitsOf l.2 j) (D.D γ j)

theorem pivotBit_translate (l : Label n) (j : Fin n) :
    pivotBit D (Mask.translate γ α) l j =
      Mask.shiftBit (pivotBit D γ l j) (bitsOf l.2 j) (D.D α j) := by
  unfold pivotBit
  rw [D.linear]
  cases bitsOf l.1 j <;> cases bitsOf l.2 j <;> cases D.D γ j <;> cases D.D α j <;> rfl

theorem pivot_bit (valid : Valid T R) (j : Fin n) :
    bitsOf (pivot D T R γ) j = pivotBit D γ (T,R) j := by
  unfold pivot MapSpec.first
  change (mask _).val.testBit j.val = _
  rw [mask_bit, Mask.shift, other_bit valid]
  rfl

theorem pivot_same (valid : Valid T R) (J : Index n) (j : Fin n)
    (same : bitsOf R j = bitsOf J j) :
    bitsOf (pivot D T R γ) j = pivotBit D γ (T,J) j := by
  rw [pivot_bit D T R γ valid]
  simp only [pivotBit, same]

theorem pivot_zero (j : Fin n) (zero : D.D γ j = false) :
    bitsOf (pivot D T R γ) j = bitsOf (other T R) j := by
  unfold pivot MapSpec.first
  change (mask _).val.testBit j.val = _
  rw [mask_bit, Mask.shift, zero]
  cases bitsOf R j <;> rfl

variable {T R} {F : Fin n → Bool} {J : Index n}

theorem pivot_on (valid : Valid T R)
    (same : ∀ j, F j = true → bitsOf R j = bitsOf J j) (j : Fin n) (hj : F j = true) :
    bitsOf (pivot D T R γ) j = pivotBit D γ (T,J) j :=
  pivot_same D T R γ valid J j (same j hj)

theorem pivot_off (support : ∀ a j, D.D a j = true → F j = true)
    (j : Fin n) (hj : F j = false) :
    bitsOf (pivot D T R γ) j = bitsOf (other T R) j :=
  pivot_zero D T R γ j (Bool.eq_false_iff.mpr (fun h => Bool.noConfusion ((support γ j h).symm.trans hj)))

private theorem split_bit (e r t : Bool) (sub : r = true → t = true) :
    e = (t && !r) ↔ (e && r) = false ∧ (e || r) = t := by
  revert sub
  cases e <;> cases r <;> cases t <;> decide

theorem first_pivot_iff (valid : Valid T R)
    (same : ∀ j, F j = true → bitsOf R j = bitsOf J j)
    (support : ∀ a j, D.D a j = true → F j = true) (E : Index n) :
    E = D.first (pivot D T R γ) R α ↔
      (∀ j, F j = true → bitsOf E j = pivotBit D (Mask.translate γ α) (T,J) j) ∧
      (∀ j, F j = false → (bitsOf E j && bitsOf R j) = false ∧
        (bitsOf E j || bitsOf R j) = bitsOf T j) := by
  rw [first_pivot]
  let a := Mask.translate γ α
  change E = pivot D T R a ↔ _
  have eq (j : Fin n) (hj : F j = false) :
      bitsOf E j = bitsOf (pivot D T R a) j ↔
        (bitsOf E j && bitsOf R j) = false ∧ (bitsOf E j || bitsOf R j) = bitsOf T j := by
    rw [pivot_off D a support j hj, other_bit valid]
    exact split_bit _ _ _ ((valid_bits T R).mp valid j)
  constructor
  · rintro rfl
    exact ⟨pivot_on D a valid same, fun j hj => (eq j hj).mp rfl⟩
  · rintro ⟨onPart,offPart⟩
    apply index_ext
    intro j
    cases hj : F j with
    | false => exact (eq j hj).mpr (offPart j hj)
    | true => exact (onPart j hj).trans (pivot_on D a valid same j hj).symm

theorem cell_pivot_on (s : Tier.Plan n) (F : Fin n → Bool) (l : Label n)
    {t : Cut n} (mem : t ∈ s.cellCuts F l) (j : Fin n) (hj : F j = true) :
    bitsOf (pivot D l.1 (recipient s.r t).2 γ) j = pivotBit D γ l j := by
  rw [← ((s.mem_cellCuts F).mp mem).2]
  apply pivot_same D _ _ γ (recipient_valid s.r t)
  change _ = (mask (fun i => F i && bitsOf (recipient s.r t).2 i)).val.testBit j.val
  rw [mask_bit, hj, Bool.true_and]

theorem cell_pivot_iff (s : Tier.Plan n) (F : Fin n → Bool) (l : Label n)
    {t : Cut n} (mem : t ∈ s.cellCuts F l)
    (support : ∀ a j, D.D a j = true → F j = true) (E : Index n) :
    let R := (recipient s.r t).2
    E = D.first (pivot D l.1 R γ) R α ↔
      (∀ j, F j = true → bitsOf E j = pivotBit D (Mask.translate γ α) l j) ∧
      (∀ j, F j = false → (bitsOf E j && bitsOf R j) = false ∧
        (bitsOf E j || bitsOf R j) = bitsOf l.1 j) := by
  rw [← ((s.mem_cellCuts F).mp mem).2]
  apply first_pivot_iff D γ α (recipient_valid s.r t) _ support
  intro j hj
  change _ = (mask (fun i => F i && bitsOf (recipient s.r t).2 i)).val.testBit j.val
  rw [mask_bit, hj, Bool.true_and]

end MSSC.RAM.Flow.DonorK
