import MSSC.CollectLoop
import MSSC.CollectSum

/-! Bound all partial accumulators by the sum over the complete
request list. The order of the dense batches is arbitrary. -/
namespace MSSC.RAM.Flow.CollectK
open Covering Covering.Bundle

variable {H W V a b n r : Nat} {m t : Mem}

variable {α : Type} {β k i : Nat} {f g h : Table n} {pos : 0 < V}
    (parts : List α) (part : α → Part n) (dest : α → Nat)
    (rows : α → Join.Label n → Nat) (labels : α → List (Join.Label n))
    {xs ys : List Request}

def allRequests (β k : Nat) (f g h : Table n) (i V : Nat) :=
  parts.flatMap fun x => requests (part x) β k f g h i V (dest x) (rows x) (labels x)

theorem Enough.first (all : Enough W m (xs ++ ys)) : Enough W m xs := by
  intro x hx
  obtain ⟨v,old,bound⟩ := all x (List.mem_append_left _ hx)
  rw [owed_append,←Nat.add_assoc] at bound
  exact ⟨v,old,ScoreK.data_le bound (Nat.le_add_right ..)⟩

theorem Enough.next (all : Enough W m (xs ++ ys))
    (done : ∀ x ∈ ys, t x.dst = m x.dst + ↑(owed xs x.dst)) : Enough W t ys := by
  intro x hx
  obtain ⟨v,old,bound⟩ := all x (List.mem_append_right _ hx)
  rw [owed_append,←Nat.add_assoc] at bound
  exact ⟨_,by rw [done x hx,old,Int.natCast_add],bound⟩

theorem Enough.perm (all : Enough W m ys) (perm : xs.Perm ys) : Enough W m xs := by
  intro x hx
  rw [owed_perm perm]
  exact all x (perm.mem_iff.mp hx)

theorem enough_parts (perm : xs.Perm (allRequests parts part dest rows labels β k f g h i V))
    (nd : (parts.map dest).Nodup) (keys : ∀ x ∈ parts, (labels x).Perm (part x).keys)
    (whole : ∀ x ∈ parts, (part x).plan.Whole (part x).field)
    (pos : 0 < V) (bits : ∀ x ∈ parts, 2*n+2*((part x).maps i).bits+7 ≤ W)
    (zero : ∀ x ∈ parts, m (dest x) = 0) : Enough W m xs := by
  apply Enough.perm _ perm
  intro e he
  obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp he
  rw [requests_dst (part x) β k f g h i V (dest x) (rows x) (labels x) _ mem]
  refine ⟨0,zero x hx,?_⟩
  rw [Nat.zero_add,allRequests,owed_parts β k f g h i V parts part dest rows labels nd keys hx]
  have width := bits x hx
  have bound := CellSumK.gross_le (part x).plan (part x).field (part x).opened (part x).maps
    β k f g h i (whole x hx) pos
  exact ShiftK.fit (by omega) bound

end MSSC.RAM.Flow.CollectK
