import HeapBounds.Radix
import HeapBounds.Sparse

/-! Trees give lists with unique keys even before removing zero entries. -/
namespace HeapBounds.Truncation.Routing.Fast
open Fast.Tree Sparse

def position (p : Word) (a b : ℕ) : Sparse.Rows State := [((false,p),a), ((true,p),b)]
def totalAt (p : Word) (a b : ℕ) : Sparse.Rows Word := [(p,a+b)]

def flatten {α : Type} (f : Word → ℕ → ℕ → Sparse.Rows α) (p : Word) : Tree → Sparse.Rows α
  | nil => []
  | node a b l r => f p a b ++
      (flatten f (p ++ [false]) l ++ flatten f (p ++ [true]) r)

abbrev states := flatten position
abbrev words := flatten totalAt

section
variable {α : Type} {f : Word → ℕ → ℕ → Sparse.Rows α} {π : α → Word}

theorem descendants (root : ∀ p a b j, j ∈ (f p a b).map Prod.fst → π j = p)
    (p : Word) (t : Tree) (j : α) (h : j ∈ (flatten f p t).map Prod.fst) :
    ∃ z, π j = p ++ z := by
  induction t generalizing p with
  | nil => simp [flatten] at h
  | node a b l r il ir =>
    simp only [flatten,List.map_append,List.mem_append] at h
    rcases h with h|h|h
    · exact ⟨[], by simpa using root p a b j h⟩
    · obtain ⟨z,e⟩ := il _ h
      exact ⟨false::z,by simpa using e⟩
    · obtain ⟨z,e⟩ := ir _ h
      exact ⟨true::z,by simpa using e⟩

theorem unique (root : ∀ p a b j, j ∈ (f p a b).map Prod.fst → π j = p)
    (base : ∀ p a b, ((f p a b).map Prod.fst).Nodup) (p : Word) (t : Tree) :
    ((flatten f p t).map Prod.fst).Nodup := by
  induction t generalizing p with
  | nil => simp [flatten]
  | node a b l r il ir =>
    simp only [flatten,List.map_append,List.nodup_append]
    refine ⟨base _ _ _,⟨il _,ir _,?_⟩,?_⟩
    · rintro j hl _ hr rfl
      obtain ⟨u,e⟩ := descendants root _ _ j hl
      obtain ⟨v,d⟩ := descendants root _ _ j hr
      simp [e] at d
    · rintro j h _ hj rfl
      have q := root _ _ _ j h
      rcases List.mem_append.mp hj with hh|hh <;>
        obtain ⟨u,e⟩ := descendants root _ _ j hh <;> simp [q] at e

theorem unique_states (p : Word) (t : Tree) :
    ((states p t).map Prod.fst).Nodup := by
  apply unique (π := Prod.snd)
  · intro p a b j h
    simp [position] at h
    rcases h with rfl|rfl <;> rfl
  · simp [position]

theorem unique_words (p : Word) (t : Tree) :
    ((words p t).map Prod.fst).Nodup := by
  apply unique (π := id)
  · simp [totalAt]
  · simp [totalAt]

variable [DecidableEq α]

@[simp] theorem hist_join (j : α) (a b : Sparse.Rows α) :
    hist j (a ++ b) = hist j a + hist j b := by simp [hist]

@[simp] theorem hist_nil (j : α) : hist j [] = 0 := rfl

theorem pack (a b : Sparse.Rows α) (nd : (b.map Prod.fst).Nodup)
    (same : ∀ j, hist j a = hist j b) : (packed a).Perm (keep b) := by
  apply (List.perm_ext_iff_of_nodup (nodup_packed a)
    ((List.Nodup.of_map Prod.fst nd).filter _)).mpr
  rintro ⟨i,x⟩
  simp only [mem_packed,List.mem_filter,same]
  by_cases h : x = 0
  · simp [h]
  · simp [h,mem_hist i x b nd h]

theorem pack_perm {t u : Sparse.Rows α} (h : t.Perm u) : (packed t).Perm (packed u) := by
  apply (List.perm_ext_iff_of_nodup (nodup_packed t) (nodup_packed u)).mpr
  intro e
  rw [mem_packed,mem_packed]
  have same : hist e.1 t = hist e.1 u :=
    (h.map (fun x : α × ℕ => if x.1 = e.1 then x.2 else 0)).sum_eq
  rw [same]
end


end HeapBounds.Truncation.Routing.Fast
