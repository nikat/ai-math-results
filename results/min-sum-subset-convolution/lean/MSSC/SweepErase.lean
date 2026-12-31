import MSSC.BankCore

/-! Row numbers are local to each tensor invocation. Dropping them
preserves all destinations and their weighted contributions. -/
namespace MSSC.RAM.Flow.SweepK
open CollectK Covering Covering.Bundle

variable {n W : Nat} {m : Mem} {xs : List Request}

def erase (r : Request) : Request := { r with row := 0 }

theorem owed_erase (xs : List Request) (j : Nat) : owed (xs.map erase) j = owed xs j := by
  rw [owed,List.map_map]
  rfl

theorem enough_erase : Enough W m (xs.map erase) ↔ Enough W m xs := by
  constructor
  · intro ok e he
    have h := ok (erase e) (List.mem_map_of_mem he)
    rw [owed_erase] at h
    exact h
  · intro ok e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    rw [owed_erase]
    exact ok r hr

theorem erase_iff (xs : List Request) (j : Nat) :
    (∃ e ∈ xs.map erase, e.dst = j) ↔ (∃ e ∈ xs, e.dst = j) := by
  constructor
  · rintro ⟨e,he,eq⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact ⟨r,hr,eq⟩
  · rintro ⟨r,hr,eq⟩
    exact ⟨erase r,List.mem_map_of_mem hr,eq⟩

theorem erase_requests (p : Part n) (β k : Nat) (f g h : Table n) (i V dst : Nat)
    (row : Join.Label n → Nat) (ls : List (Join.Label n)) :
    (requests p β k f g h i V dst row ls).map erase =
      requests p β k f g h i V dst (fun _ => 0) ls := by
  rw [requests,List.map_map]
  rfl

theorem erase_allRequests {α : Type} (parts : List α) (part : α → Part n) (dest : α → Nat)
    (rows : α → Join.Label n → Nat) (labels : α → List (Join.Label n))
    (β k : Nat) (f g h : Table n) (i V : Nat) :
    (allRequests parts part dest rows labels β k f g h i V).map erase =
      allRequests parts part dest (fun _ _ => 0) labels β k f g h i V := by
  simp only [allRequests,List.map_flatMap,erase_requests]

end MSSC.RAM.Flow.SweepK
