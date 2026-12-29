import HeapBounds.SortingBoardPerm

/-! Pairing depends on the tags alone, so forgetting the extra data
carried by physical rows commutes with the schedule. -/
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
variable {n : ℕ} {β γ : Type} (p : Plan α) (k : ℕ) (tag : β → Tag α)
  (test : α → Bool) (xs : List β)

def arrange := (p.schedule k (fun i => tag (xs.get i)) test).map (Duo.map xs.get)

theorem arrange_get (f : Fin n → β) (e : xs.length = n)
    (h : ∀ i, xs.get i = f (Fin.cast e i)) :
    p.arrange k tag test xs =
      (p.schedule k (fun i => tag (f i)) test).map (Duo.map f) := by
  subst n
  have : xs.get = f := funext h
  rw [arrange,this]

theorem arrange_ofFn (f : Fin n → β) :
    p.arrange k tag test (List.ofFn f) =
      (p.schedule k (fun i => tag (f i)) test).map (Duo.map f) :=
  p.arrange_get k tag test _ f (List.length_ofFn) (by intro i; simp; rfl)

theorem arrange_map (f : β → γ) (tag' : γ → Tag α) (h : ∀ x, tag' (f x) = tag x) :
    p.arrange k tag' test (xs.map f) = (p.arrange k tag test xs).map (Duo.map f) := by
  conv_lhs => rw [← List.ofFn_get xs,List.map_ofFn,arrange_ofFn]
  simp only [arrange,List.map_map,Function.comp_apply,h]
  rfl

variable {p k tag test xs} {s : Sample k}

abbrev Ready (p : Plan α) (k : ℕ) (s : Sample k) (tag : β → Tag α) (test : α → Bool)
    (xs : List β) := p.Counts k s (fun i => tag (xs.get i)) test

namespace Ready
variable (h : p.Ready k s tag test xs) (he : Even xs.length)
include h he

theorem permutation :
    ((p.arrange k tag test xs).map (fun z => z.2.1) ++
      (p.arrange k tag test xs).map (fun z => z.2.2)).Perm xs := by
  have u := (Counts.perm h he).map xs.get
  simp only [List.map_append,List.map_map,List.map_ofFn,Function.comp_def,id_eq,List.ofFn_get] at u
  simp only [arrange,List.map_map]
  exact u

theorem length : 2 * (p.arrange k tag test xs).length = xs.length := by
  simpa [two_mul] using (permutation h he).length_eq

theorem allowed (z) (hz : z ∈ p.arrange k tag test xs) : Duo.Allowed test (Duo.map tag z) := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  exact Counts.valid h he u hu

theorem invoice (g l w : α → α → ℝ) :
    ((p.arrange k tag test xs).map (fun z => 32 * Duo.rate g l w (Duo.map tag z))).sum /
      (2:ℝ)^k = p.predicted g l w k s := by
  rw [arrange,List.map_map]
  exact Counts.bill h he _ _ _

end Ready
end Plan
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Plan.Ready.permutation
#print axioms HeapBounds.Inventory.Pairing.Plan.Ready.invoice
