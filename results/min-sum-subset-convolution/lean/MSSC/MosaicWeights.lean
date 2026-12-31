import MSSC.MosaicCode

/-! Input weights depend only on the tails and the right list.
Every matching pair determines the output weight on the selected suffix. -/
namespace MSSC.RAM.Flow.MosaicK.Code
open Covering Covering.Bundle Kron DonorK

variable {n t m u v b w d A B : Nat} (C : Code n t m u v b w d)

theorem rawX_length (X : Table n) :
    (C.rawX X).length = C.parts.heads.length*C.parts.tails.length := by
  simp only [rawX,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]

theorem rawB_length (Y : Table n) :
    (C.rawB Y).length = C.parts.right.length := List.length_map _

theorem rawX_weight (X : Table n)
    (left : ∀ E ∈ C.parts.tails, suffixWeight (pack C.loc E) = A) :
    ∀ e ∈ C.rawX X, suffixWeight e.2.1 = A := by
  intro e he
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp he
  obtain ⟨E,hE,rfl⟩ := List.mem_map.mp h
  exact left E hE

theorem rawB_weight (Y : Table n)
    (right : ∀ E ∈ C.parts.right, suffixWeight (pack C.loc E) = B) :
    ∀ e ∈ C.rawB Y, suffixWeight e.2.1 = B := by
  intro e he
  obtain ⟨E,hE,rfl⟩ := List.mem_map.mp he
  exact right E hE

theorem left_weight (left : ∀ E ∈ C.parts.tails, suffixWeight (pack C.loc E) = A)
    {x : Head n t} (hx : x ∈ C.parts.left) : suffixWeight (pack C.loc x.2) = A := by
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp hx
  obtain ⟨E,hE,rfl⟩ := List.mem_map.mp h
  rw [Parts.put,pack_outside C.parts.field C.loc C.off]
  exact left E hE

variable {p : Part n} {i : Nat} {l : Join.Label n} {γ : Mask.Addr (p.stage i).D.bits}
    {x : Source (p.stage i).D} {y : Index n}

theorem match_disjoint (off : ∀ a k j, C.loc a k = some j → p.field j = false)
    (hit : Matches p i l γ x y) :
    suffixDisjoint (pack C.loc x.2) (pack C.loc y) (pack C.loc l.1) := by
  apply (pack_iff ..).mpr
  rintro j ⟨a,k,eq⟩
  exact hit.2.2.2.2 j (off a k j eq)

theorem match_weight (C : Code n (p.stage i).D.bits m u v b w d)
    (left : ∀ E ∈ C.parts.tails, suffixWeight (pack C.loc E) = A)
    (right : ∀ E ∈ C.parts.right, suffixWeight (pack C.loc E) = B)
    (off : ∀ a k j, C.loc a k = some j → p.field j = false)
    (hx : x ∈ C.parts.left) (hy : y ∈ C.parts.right) (hit : Matches p i l γ x y) :
    suffixWeight (pack C.loc l.1) = A+B := by
  rw [(C.match_disjoint off hit).weight,C.left_weight left hx,right y hy]

end MSSC.RAM.Flow.MosaicK.Code
