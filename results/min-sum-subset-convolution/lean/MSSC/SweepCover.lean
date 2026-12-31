import MSSC.SweepPerm
import MSSC.SweepErase

/-! After dropping the local row numbers the sweep covers exactly
the split requests, with all occurrences counted. -/
namespace MSSC.RAM.Flow.SweepK
open Covering Covering.Bundle CollectK

variable {α δ : Type} {n : Nat}
    (tasks : List δ) (jobs : δ → List Request)
    (parts : δ → List α) (rows : δ → α → Join.Label n → Nat)
    (labels : δ → α → List (Join.Label n)) (ps : List α) (keys : α → List (Join.Label n))
    (part : α → Part n) (dest : α → Nat) (β k : Nat) (f g h : Table n) (i V : Nat)

theorem cover_perm
    (perm : (tasks.flatMap fun d => (parts d).flatMap fun t =>
      (labels d t).map fun l => (t,l)).Perm (ps.flatMap fun t => (keys t).map fun l => (t,l)))
    (batch : ∀ d ∈ tasks,
      (jobs d).Perm (allRequests (parts d) part dest (rows d) (labels d) β k f g h i V)) :
    ((tasks.flatMap jobs).map erase).Perm
      (allRequests ps part dest (fun _ _ => 0) keys β k f g h i V) := by
  rw [List.map_flatMap]
  refine List.Perm.trans ?_ (requests_perm tasks parts labels ps keys part dest β k f g h i V perm)
  apply Tier.flatMap_perm
  intro d hd
  have h := (batch d hd).map erase
  rw [erase_allRequests] at h
  exact h

theorem cover_length (cover : ((tasks.flatMap jobs).map erase).Perm
    (allRequests ps part dest (fun _ _ => 0) keys β k f g h i V))
    (all : ∀ t ∈ ps, (keys t).Perm (part t).keys) :
    (tasks.map fun d => (jobs d).length).sum = (ps.map fun t => (part t).keys.length).sum := by
  have eq := cover.length_eq
  rw [List.length_map,List.length_flatMap] at eq
  exact eq.trans (requests_total_length β k f g h i V ps part dest (fun _ _ => 0) keys all)

end MSSC.RAM.Flow.SweepK
