import MSSC.MountPlan

/-! Exact addresses written by an installation. The only mutable
slots belong to packets, disjoint from both headers and reset words. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle

variable {n : Nat} (A : Plan n) (ps : List (Part n)) (i J B : Nat)

private theorem header_mem (p : Part n) (l : Nat)
    (lo : ScoreK.offset J+3 ≤ A.root p) :
    l ∈ (A.heads p i J B).map Prod.fst ↔
      A.setup p J ≤ l ∧ l ≤ A.root p-ScoreK.offset J := by
  rw [heads,words_mem,header_length,setup]
  omega

theorem set_iff (l : Nat) (low : ∀ p ∈ ps, ScoreK.offset J+3 ≤ A.root p) :
    l ∈ A.set ps i J B ↔ ∃ p ∈ ps,
      (A.setup p J ≤ l ∧ l ≤ A.root p-ScoreK.offset J) ∨
      (A.pt p ≤ l ∧ l < A.pt p+2*(A.keys p).length+8) := by
  rw [set,List.map_flatMap,List.mem_flatMap]
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  rw [fields,List.map_append,List.mem_append,A.header_mem i J B p l (low p hp),
    packet,words_mem,CollectK.blank_length,Nat.add_assoc]

theorem set_sub : A.set ps i J B ⊆ (A.table ps i J B).map Prod.fst := by
  intro l hl
  rw [set,List.map_flatMap,List.mem_flatMap] at hl
  obtain ⟨p,hp,h⟩ := hl
  rw [table,List.map_flatMap,List.mem_flatMap]
  exact ⟨p,hp,List.mem_cons_of_mem _ h⟩

private theorem separate {α : Type} (xs : List α) (f g : α → List Nat)
    (nt : (xs.flatMap fun x => f x ++ g x).Nodup) (p : α) (hp : p ∈ xs)
    (q : α) (hq : q ∈ xs) (l : Nat) (hl : l ∈ f p) (hm : l ∈ g q) : False := by
  obtain ⟨single,across⟩ := List.pairwise_flatMap.mp nt
  obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨b,hb,rfl⟩ := List.mem_iff_getElem.mp hq
  have diff := List.pairwise_iff_getElem.mp across
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact diff a b ha hb h l (List.mem_append_left _ hl) l (List.mem_append_right _ hm) rfl
  · subst b
    exact (List.pairwise_append.mp (single _ (List.getElem_mem ha))).2.2 l hl l hm rfl
  · exact diff b a hb ha h l (List.mem_append_right _ hm) l (List.mem_append_left _ hl) rfl

private theorem outside (nt : ((A.table ps i J B).map Prod.fst).Nodup)
    (p : Part n) (hp : p ∈ ps) (l : Nat)
    (hl : l ∈ (A.root p+2) :: (A.heads p i J B).map Prod.fst) :
    l ∉ SweepK.slots ps A.pt A.keys := by
  intro h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  simp only [table,List.map_flatMap,writes,fields,List.map_cons,List.map_append] at nt
  apply separate ps (fun u => (A.root u+2) :: (A.heads u i J B).map Prod.fst)
    (fun u => (A.packet u i).map Prod.fst) nt p hp q hq _ hl
  rw [packet,words_mem,CollectK.blank_length,CollectK.slotOf,CollectK.slot]
  omega

theorem header_off (low : ∀ p ∈ ps, ScoreK.offset J+3 ≤ A.root p)
    (nt : ((A.table ps i J B).map Prod.fst).Nodup) (p : Part n) (hp : p ∈ ps)
    (l : Nat) (hl : A.setup p J ≤ l) (hr : l ≤ A.root p-ScoreK.offset J) :
    l ∉ SweepK.slots ps A.pt A.keys :=
  A.outside ps i J B nt p hp l
    (List.mem_cons_of_mem _ ((A.header_mem i J B p l (low p hp)).mpr ⟨hl,hr⟩))

theorem pad_off (nt : ((A.table ps i J B).map Prod.fst).Nodup)
    (p : Part n) (hp : p ∈ ps) : A.root p+2 ∉ SweepK.slots ps A.pt A.keys :=
  A.outside ps i J B nt p hp _ List.mem_cons_self

end MSSC.RAM.Flow.MountK.Plan
