import MSSC.MosaicMask

/-! A left row consists of one address and one shifted prefix.
The second list ranges over the complement of the ordinary prefix. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering Covering.Bundle GridK Kron FuseK DonorK

variable {n m t u v b c s r d w : Nat}

abbrev Head (n t : Nat) := Mask.Addr t × Index n

structure Parts (n t : Nat) where
  field : Fin n → Bool
  heads : List (Head n t)
  tails : List (Index n)
  right : List (Index n)
  hn : heads.Nodup
  tn : tails.Nodup
  rn : right.Nodup
  outer : ∀ a ∈ heads, outerMask field a.2 = a.2
  inner : ∀ E ∈ tails, innerMask field E = E

namespace Parts

variable (P : Parts n t)

def get (x : Head n t) := (x.1,outerMask P.field x.2)
def put (a : Head n t) (E : Index n) : Head n t :=
  (a.1,joinMask P.field (bitsOf a.2) E)

def left := P.heads.flatMap fun a => P.tails.map (P.put a)

theorem get_put {a : Head n t} (ha : a ∈ P.heads) (E : Index n) :
    P.get (P.put a E) = a := by
  simp only [get,put,outer_join,P.outer a ha]

theorem tail_put (a : Head n t) {E : Index n} (hE : E ∈ P.tails) :
    innerMask P.field (P.put a E).2 = E :=
  (innerMask_join ..).trans (P.inner E hE)

theorem put_get (x : Head n t) : P.put (P.get x) (innerMask P.field x.2) = x :=
  Prod.ext rfl (splice ..)

theorem mem_left (x : Head n t) :
    x ∈ P.left ↔ P.get x ∈ P.heads ∧ innerMask P.field x.2 ∈ P.tails := by
  constructor
  · intro h
    obtain ⟨a,ha,h'⟩ := List.mem_flatMap.mp h
    obtain ⟨E,hE,rfl⟩ := List.mem_map.mp h'
    rw [P.get_put ha,P.tail_put _ hE]
    exact ⟨ha,hE⟩
  · rintro ⟨ha,hE⟩
    exact List.mem_flatMap.mpr ⟨_,ha,List.mem_map.mpr ⟨_,hE,P.put_get _⟩⟩

theorem left_nodup : P.left.Nodup := by
  let inv := fun x : Head n t => (P.get x,innerMask P.field x.2)
  have eq : P.left.map inv = P.heads.flatMap fun a => P.tails.map (Prod.mk a) := by
    rw [left,List.map_flatMap,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro a ha
    rw [List.map_map]
    apply List.map_congr_left
    intro E hE
    simp only [Function.comp_apply,inv,P.get_put ha,P.tail_put _ hE]
  have nd : (P.left.map inv).Nodup := by rw [eq]; exact product_nodup P.hn P.tn
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at nd
  exact nd.imp fun h e => h (congrArg inv e)

end Parts

end MSSC.RAM.Flow.MosaicK
