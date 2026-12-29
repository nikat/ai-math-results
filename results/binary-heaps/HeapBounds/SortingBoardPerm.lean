import HeapBounds.SortingBoard

/-! Every physical position participates in exactly one pair. This
property applies also to the arbitrarily paired spare slots. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Finset
open HeldSites.Calendar.Matching (frequency frequency_eq)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000
set_option Elab.async false
variable {α : Type} [Fintype α] [LinearOrder α]



namespace Plan
variable {n : ℕ} {p : Plan α} {k : ℕ} {label : Fin n → Tag α} {test : α → Bool}
namespace Board
variable (a : p.Board k label test)

def column (b : Bool) := List.ofFn (fun i => a.place ((Fintype.equivFin a.Tickets).symm i,b))

theorem permutation :
    (a.pairs.map (fun z => z.2.1) ++ a.pairs.map (fun z => z.2.2)).Perm
       (List.ofFn (id : Fin n → Fin n)) := by
  simp only [pairs,List.map_ofFn]
  change (a.column true ++ a.column false).Perm _
  have nd (b : Bool) : (a.column b).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j e
    exact (Fintype.equivFin a.Tickets).symm.injective (Prod.mk.inj (a.place.injective e)).1
  have dis : (a.column true).Disjoint (a.column false) := by
    intro x hx hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,e⟩ := List.mem_ofFn.mp hy
    exact Bool.false_ne_true (Prod.mk.inj (a.place.injective e)).2
  rw [List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨nd true,nd false,
    fun _ hx _ hy h => dis hx (h.symm ▸ hy)⟩) (List.nodup_ofFn.mpr Function.injective_id)]
  intro x
  rw [List.mem_append]
  apply iff_of_true _ (List.mem_ofFn.mpr ⟨x,rfl⟩)
  obtain ⟨⟨t,b⟩,rfl⟩ := a.place.surjective x
  obtain ⟨i,rfl⟩ := (Fintype.equivFin a.Tickets).symm.surjective t
  cases b
  · exact .inr (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · exact .inl (List.mem_ofFn.mpr ⟨i,rfl⟩)

end Board

def schedule (p : Plan α) (k : ℕ) (label : Fin n → Tag α) (test : α → Bool) : List (Duo (Fin n)) :=
  if e : Nonempty (p.Board k label test) then (Classical.choice e).pairs else []

namespace Counts
variable {s : Sample k} (h : p.Counts k s label test) (he : Even n)
include h he

theorem ready : ∃ a : p.Board k label test, p.schedule k label test = a.pairs := by
  obtain ⟨e,u⟩ := h.arrange (by simpa using he)
  have a : Nonempty (p.Board k label test) := ⟨⟨s,h,e,u⟩⟩
  exact ⟨Classical.choice a,dite_eq_left a⟩

theorem perm :
    ((p.schedule k label test).map (fun z => z.2.1) ++
      (p.schedule k label test).map (fun z => z.2.2)).Perm
      (List.ofFn (id : Fin n → Fin n)) := by
  obtain ⟨a,q⟩ := h.ready he
  rw [q]
  exact a.permutation

theorem valid (z) (hz : z ∈ p.schedule k label test) : Duo.Allowed test (Duo.map label z) := by
  obtain ⟨a,q⟩ := h.ready he
  rw [q,Board.pairs] at hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  exact a.valid _

theorem bill (g l w : α → α → ℝ) :
    ((p.schedule k label test).map (fun z => 32 * Duo.rate g l w (Duo.map label z))).sum /
      (2:ℝ)^k = p.predicted g l w k s := by
  obtain ⟨a,q⟩ := h.ready he
  rw [q,a.invoice]
  exact a.counts.same h _ _ _

end Counts
end Plan
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Plan.Counts.bill
