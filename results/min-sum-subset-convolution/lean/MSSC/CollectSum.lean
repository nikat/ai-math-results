import MSSC.CollectData

/-! Each split contributes its dense mass at a single destination.
The requests may be interleaved arbitrarily, and only the destination
addresses need to distinguish the split occurrences. -/
namespace MSSC.RAM.Flow.CollectK
open Covering Covering.Bundle

theorem owed_append (xs ys : List Request) (j : Nat) :
    owed (xs ++ ys) j = owed xs j + owed ys j := by
  rw [owed,List.map_append,List.sum_append]
  rfl

theorem owed_perm {xs ys : List Request} (h : xs.Perm ys) (j : Nat) :
    owed xs j = owed ys j :=
  (h.map (fun e : Request => if j = e.dst then e.value else 0)).sum_nat

variable {α : Type} (items : List α) (make : α → List Request)

theorem owed_flatMap (j : Nat) :
    owed (items.flatMap make) j = (items.map fun x => owed (make x) j).sum := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,owed_append,ih,List.map_cons,List.sum_cons]

theorem owed_flatMap_off (dst : α → Nat)
    (toDst : ∀ x ∈ items, ∀ e ∈ make x, e.dst = dst x)
    {j : Nat} (away : j ∉ items.map dst) : owed (items.flatMap make) j = 0 := by
  apply owed_absent
  intro e he eq
  obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp he
  exact away (List.mem_map.mpr ⟨x,hx,(eq.trans (toDst x hx e mem)).symm⟩)

theorem owed_flatMap_at (dst : α → Nat) (nd : (items.map dst).Nodup)
    (toDst : ∀ x ∈ items, ∀ e ∈ make x, e.dst = dst x)
    {x : α} (hx : x ∈ items) :
    owed (items.flatMap make) (dst x) = owed (make x) (dst x) := by
  induction items with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have rest := fun z hz => toDst z (List.mem_cons_of_mem y hz)
    rw [List.flatMap_cons,owed_append]
    rcases List.mem_cons.mp hx with rfl | mem
    · rw [owed_flatMap_off ys make dst rest nd.1,Nat.add_zero]
    · have miss : dst x ≠ dst y := fun eq => nd.1 (List.mem_map.mpr ⟨x,mem,eq⟩)
      rw [owed_absent (make y) (dst x) (fun e he => by
        rw [toDst y List.mem_cons_self e he]; exact miss),Nat.zero_add,ih nd.2 rest mem]

variable {n : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i V dst : Nat)
    (row : Join.Label n → Nat) (ls : List (Join.Label n))

def requests : List Request :=
  ls.map fun l => ⟨row l,134*2^n+l.1.val,CellSumK.weight p.plan p.field p.maps i l,dst,
    AxisK.Z β k f g h p.plan.r l.1,DonorK.denseCount p β k f g h i V l⟩

theorem requests_length : (requests p β k f g h i V dst row ls).length = ls.length :=
  List.length_map _

theorem requests_dst : ∀ e ∈ requests p β k f g h i V dst row ls, e.dst = dst := by
  intro e he
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp he
  rfl

theorem owed_requests_off {j : Nat} (ne : j ≠ dst) :
    owed (requests p β k f g h i V dst row ls) j = 0 :=
  owed_absent _ _ (fun e he => fun eq => ne (eq.trans (requests_dst p β k f g h i V dst row ls e he)))

variable {ls}

theorem owed_requests (keys : ls.Perm p.keys) :
    owed (requests p β k f g h i V dst row ls) dst = p.gross β k f g h i V := by
  rw [DonorK.gross_eq p β k f g h i V keys,owed,requests,List.map_map]
  simp only [Function.comp_def,Request.value,↓reduceIte]

/-- The index type can record distinct occurrences of the same split. -/
theorem owed_parts (parts : List α) (part : α → Part n) (dest : α → Nat)
    (rows : α → Join.Label n → Nat) (labels : α → List (Join.Label n))
    (nd : (parts.map dest).Nodup) (keys : ∀ x ∈ parts, (labels x).Perm (part x).keys)
    {x : α} (hx : x ∈ parts) :
    owed (parts.flatMap fun y => requests (part y) β k f g h i V (dest y) (rows y) (labels y))
      (dest x) = (part x).gross β k f g h i V := by
  rw [owed_flatMap_at parts _ dest nd
    (fun y _ => requests_dst (part y) β k f g h i V (dest y) (rows y) (labels y)) hx]
  exact owed_requests _ _ _ _ _ _ _ _ _ _ (keys x hx)

theorem requests_total_length (parts : List α) (part : α → Part n) (dest : α → Nat)
    (rows : α → Join.Label n → Nat) (labels : α → List (Join.Label n))
    (keys : ∀ x ∈ parts, (labels x).Perm (part x).keys) :
    (parts.flatMap fun y => requests (part y) β k f g h i V (dest y) (rows y) (labels y)).length =
      (parts.map fun y => (part y).keys.length).sum := by
  rw [List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  rw [requests_length]
  exact (keys y hy).length_eq

end MSSC.RAM.Flow.CollectK
