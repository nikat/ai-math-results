import MSSC.MosaicCore

/-! The physical request tape does not include the target or the
modular count. One copy is sufficient for all trial moduli. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering Covering.Bundle Kron FuseK DonorK GridK RingK FoldK CollectK

variable {n m t u v b c s r d w K L β k q H W V i x : Nat}
    {f g h : Table n} {ρ : Roles} {st : Mem}

variable {α : Type} (parts : List α) (part : α → Part n) (dest : α → Nat)
    (rows : α → Join.Label n → Nat) (labels : α → List (Join.Label n))
    (β k : Nat) (f g h : Table n) (i V : Nat)

theorem tape_eq (V' : Nat) :
    tape (allRequests parts part dest rows labels β k f g h i V) =
      tape (allRequests parts part dest rows labels β k f g h i V') := by
  simp only [tape,allRequests,List.flatMap_assoc,requests,List.flatMap_map,
    Request.words]

theorem size_eq (V' : Nat) :
    (allRequests parts part dest rows labels β k f g h i V).length =
      (allRequests parts part dest rows labels β k f g h i V').length := by
  simp only [allRequests,List.length_flatMap,requests_length]

variable {G : GridK.Grid u d} {F : GridK.Grid b d} {dir rem a pow : Nat} {R : Nat → Prop}
    {xs ys : List Request}

theorem place_change (rd : Place H W x dir rem a pow R st G F xs)
    (same : xs.length = ys.length) (eq : tape xs = tape ys) :
    Place H W x dir rem a pow R st G F ys := by
  refine ⟨rd.start,rd.last,rd.ptr,rd.low,rd.high,?_,rd.sep,?_,rd.lo,?_,rd.fit,?_⟩
  · rw [←same]; exact rd.dirs
  · rw [←eq]; exact rd.input
  · rw [←same]; exact rd.hi
  · rw [←same]; exact rd.protect

end MSSC.RAM.Flow.MosaicK
