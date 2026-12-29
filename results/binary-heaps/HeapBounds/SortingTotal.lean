import HeapBounds.SortingHigher
import HeapBounds.SortingPrior

/-! Off-support lists still require executable continuations.
A list outside the census range is paired in its two consecutive
halves, and no active pairs are requested in that case. -/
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
variable {β γ : Type}

def loose (xs : List β) : List (Duo β) :=
  let n := xs.length / 2
  ((xs.take n).zip (xs.drop n)).map (fun z => (Kind.free,z))

theorem loose_map (xs : List β) (f : β → γ) :
    loose (xs.map f) = (loose xs).map (Duo.map f) := by
  simp only [loose,List.length_map,← List.map_take,← List.map_drop,List.zip_map,
    List.map_map]
  rfl

theorem loose_perm (xs : List β) (he : Even xs.length) :
    ((loose xs).map (fun z => z.2.1) ++ (loose xs).map (fun z => z.2.2)).Perm xs := by
  let n := xs.length / 2
  have e : (xs.take n).length = (xs.drop n).length := by
    simp [n]
    obtain ⟨m,hm⟩ := he
    omega
  obtain ⟨h,g⟩ := Upper.Wake.Policy.zip_sides e
  simp only [loose,List.map_map]
  change (((xs.take n).zip (xs.drop n)).map Prod.fst ++
    ((xs.take n).zip (xs.drop n)).map Prod.snd).Perm xs
  rw [h,g,List.take_append_drop]

variable (p : Plan α) (k : ℕ) (tag : β → Tag α) (test : α → Bool) (xs : List β)

def can (p : Plan α) (k : ℕ) (test : α → Bool) (ys : List (Tag α)) :=
  ∃ s : Sample k, p.Counts k s ys.get test

def totalArrange :=
  if p.can k test (xs.map tag) then p.arrange k tag test xs else loose xs

theorem total_map (f : β → γ) (tag' : γ → Tag α) (h : ∀ x, tag' (f x) = tag x) :
    p.totalArrange k tag' test (xs.map f) = (p.totalArrange k tag test xs).map (Duo.map f) := by
  have e : tag' ∘ f = tag := funext h
  rw [totalArrange,totalArrange,List.map_map,e,p.arrange_map k tag test xs f tag' h,loose_map]
  split <;> rfl

theorem total_permutation (he : Even xs.length) :
    ((p.totalArrange k tag test xs).map (fun z => z.2.1) ++
      (p.totalArrange k tag test xs).map (fun z => z.2.2)).Perm xs := by
  unfold totalArrange
  split
  · rename_i h
    obtain ⟨s,q⟩ := h
    exact Ready.permutation (of_map q rfl) he
  · exact loose_perm _ he

theorem total_length (he : Even xs.length) :
    2 * (p.totalArrange k tag test xs).length = xs.length := by
  simpa [two_mul] using (p.total_permutation k tag test xs he).length_eq

variable {p k tag test xs}

theorem total_eq {s : Sample k} (h : p.Ready k s tag test xs) :
    p.totalArrange k tag test xs = p.arrange k tag test xs := by
  have c : p.can k test (xs.map tag) := by
    refine ⟨s,?_⟩
    change p.Ready k s id test (xs.map tag)
    apply of_index h (by simp)
    intro i
    simp
  exact ite_eq_left c

end Plan
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Plan.total_permutation
