import MSSC.LetterCore

/-! Retrieve a full right operand from a recorded cell label and
transfer agreement on the observed positions to local counts. -/
namespace MSSC.RAM.Flow.PanelK
open Covering Covering.Bundle DonorK GridK MosaicK

variable {n m s : Nat} (p : Part n) (F : Fin n → Bool)
    (slot : Fin m → Fin s → Fin n) (l : Join.Label n)

theorem recipient (hl : l ∈ p.keys) :
    l.1 ∈ p.plan.ts ∧ ∃ y ∈ p.plan.js, ∀ j, p.field j = true → rightBit l y j := by
  have key : l ∈ p.plan.cellKeys p.field := (List.mem_filter.mp hl).1
  have target := (p.plan.fiber_key key).1
  obtain ⟨c,hc,eq⟩ := (p.plan.mem_cellKeys p.field).mp key
  have mem : (Join.recipient p.plan.r c).2 ∈ rights p.plan p.field l :=
    List.mem_map.mpr ⟨c,(p.plan.mem_cellCuts p.field).mpr ⟨hc,eq⟩,rfl⟩
  obtain ⟨_,agree,right⟩ := (mem_rights_js p.plan p.field l key).mp mem
  exact ⟨(Tier.mem_allowed (Tier.target p.plan.r) p.plan.hp p.plan.len _).mpr target,
    _,right,agree⟩

theorem local_eq (y : Index n) (right : ∀ j, p.field j = true → rightBit l y j)
    (j : Fin m) : localCount p slot j y = localCount p slot j l.2 := by
  apply List.countP_congr
  intro a _
  cases h : p.field (slot j a) with
  | false => rfl
  | true =>
    have eq : bitsOf y (slot j a) = bitsOf l.2 (slot j a) := right _ h
    rw [eq]

theorem outer_eq (outer : ∀ j, F j = true → p.field j = true) (y : Index n)
    (right : ∀ j, p.field j = true → rightBit l y j) (j : Fin n) (hj : F j = true) :
    bitsOf y j = bitsOf l.2 j := right j (outer j hj)

theorem count_eq (x y : Index n) (js : List (Fin n))
    (same : ∀ j ∈ js, bitsOf x j = bitsOf y j) :
    js.countP (bitsOf x) = js.countP (bitsOf y) :=
  List.countP_congr fun j hj => by rw [same j hj]

end MSSC.RAM.Flow.PanelK
