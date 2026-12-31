import MSSC.CollectCore

/-! The sweep may process labels in any order, with repeated
occurrences retained. Reading by task instead of by split gives a
permutation of the same requests. -/
namespace MSSC.RAM.Flow.SweepK
open Covering Covering.Bundle CollectK

variable {α δ γ : Type} {n : Nat}

private theorem flatMap_both (xs : List α) (f g : α → List γ) :
    (xs.flatMap fun x => f x ++ g x).Perm (xs.flatMap f ++ xs.flatMap g) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,List.append_assoc,
      List.append_assoc]
    apply List.Perm.append_left
    exact (List.Perm.append_left _ ih).trans (List.perm_append_comm_assoc ..)

theorem flatMap_swap (tasks : List δ) (ps : List α) (f : δ → α → List γ) :
    (tasks.flatMap fun d => ps.flatMap (f d)).Perm
      (ps.flatMap fun t => tasks.flatMap fun d => f d t) := by
  induction tasks with
  | nil => simp
  | cons d tasks ih =>
    simp only [List.flatMap_cons]
    exact (List.Perm.append_left _ ih).trans
      (flatMap_both ps (f d) (fun t => tasks.flatMap fun e => f e t)).symm

variable (tasks : List δ) (parts : δ → List α) (labels : δ → α → List (Join.Label n))
    (ps : List α) (keys : α → List (Join.Label n))

theorem labels_perm_of_perm (all : ∀ d ∈ tasks, (parts d).Perm ps)
    (cover : ∀ t ∈ ps, (tasks.flatMap fun d => labels d t).Perm (keys t)) :
    (tasks.flatMap fun d => (parts d).flatMap fun t => (labels d t).map fun l => (t,l)).Perm
      (ps.flatMap fun t => (keys t).map fun l => (t,l)) := by
  let f := fun d t => (labels d t).map fun l => (t,l)
  refine List.Perm.trans ?_ ((flatMap_swap tasks ps f).trans ?_)
  · apply Tier.flatMap_perm
    intro d hd
    exact (all d hd).flatMap_right (f d)
  · apply Tier.flatMap_perm
    intro t ht
    have h := (cover t ht).map (Prod.mk t)
    rw [List.map_flatMap] at h
    exact h

theorem labels_perm (all : ∀ d ∈ tasks, parts d = ps)
    (cover : ∀ t ∈ ps, (tasks.flatMap fun d => labels d t).Perm (keys t)) :
    (tasks.flatMap fun d => (parts d).flatMap fun t => (labels d t).map fun l => (t,l)).Perm
      (ps.flatMap fun t => (keys t).map fun l => (t,l)) :=
  labels_perm_of_perm tasks parts labels ps keys (fun d hd => .of_eq (all d hd)) cover

variable (part : α → Part n) (dest : α → Nat) (β k : Nat) (f g h : Table n) (i V : Nat)

theorem requests_perm
    (perm : (tasks.flatMap fun d => (parts d).flatMap fun t =>
      (labels d t).map fun l => (t,l)).Perm (ps.flatMap fun t => (keys t).map fun l => (t,l))) :
    (tasks.flatMap fun d => allRequests (parts d) part dest (fun _ _ => 0) (labels d)
      β k f g h i V).Perm (allRequests ps part dest (fun _ _ => 0) keys β k f g h i V) := by
  let encode : α × Join.Label n → Request := fun ⟨t,l⟩ =>
    let p := part t
    ⟨0,134*2^n+l.1.val,CellSumK.weight p.plan p.field p.maps i l,dest t,
      AxisK.Z β k f g h p.plan.r l.1,DonorK.denseCount p β k f g h i V l⟩
  have h := perm.map encode
  simp only [List.map_flatMap,List.map_map] at h
  exact h

theorem requests_perm_of_labels (all : ∀ d ∈ tasks, parts d = ps)
    (cover : ∀ t ∈ ps, (tasks.flatMap fun d => labels d t).Perm (keys t)) :
    (tasks.flatMap fun d => allRequests (parts d) part dest (fun _ _ => 0) (labels d)
      β k f g h i V).Perm (allRequests ps part dest (fun _ _ => 0) keys β k f g h i V) :=
  requests_perm tasks parts labels ps keys part dest β k f g h i V
    (labels_perm tasks parts labels ps keys all cover)

end MSSC.RAM.Flow.SweepK
