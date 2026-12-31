import HeapBounds.PackSort

/-! Attach perfect heaps under an ordered set of keys. Moving the list of
subheaps forward by the height ensures that each new ancestor dominates
the attached heap. -/

namespace HeapBounds.Repack
open HeapBounds.Tree

variable {N j : ℕ}

def tops (xs : List Item) : Multiset ℕ := xs.map Prod.fst
def sides (xs : List Item) : Multiset Tree := xs.map Prod.snd

@[simp] theorem tops_cons (x : Item) (xs : List Item) :
    tops (x::xs) = {x.1} + tops xs := by simp [tops]
@[simp] theorem sides_cons (x : Item) (xs : List Item) :
    sides (x::xs) = x.2 ::ₘ sides xs := by simp [sides]
@[simp] theorem tops_append (xs ys : List Item) :
    tops (xs ++ ys) = tops xs + tops ys := by simp [tops]
@[simp] theorem sides_append (xs ys : List Item) :
    sides (xs ++ ys) = sides xs + sides ys := by simp [sides]

def Column (j : ℕ) (xs : List Item) := ∀ a ∈ xs, Perfect j a.2
def Guarded (σ : Ranks N) (xs : List Item) := ∀ a ∈ xs,
  a.2.Heap (value σ) ∧ ∀ z ∈ a.2.keys, value σ z ≤ value σ a.1

/-- Preorder places a key before the two subtrees. Passing to the left
consumes one unit of offset. Passing to the right uses one key followed
by equally many leaf positions in the completed left subtree. -/
theorem preorder (p d : ℕ) (xs : List Item) (col : Column j xs) (off : p ≤ d)
    (cap : d + 2^p ≤ xs.length) :
    ∃ t, Perfect (j+p) t ∧
      lab t = tops (xs.take (2^p-1)) + labels (sides ((xs.drop d).take (2^p))) ∧
      ∀ σ : Ranks N, Sorted σ xs → Guarded σ xs →
        t.Heap (value σ) ∧ ∀ z ∈ t.keys, ∃ a ∈ xs, value σ z ≤ value σ a.1 := by
  induction p generalizing d xs with
  | zero =>
    have nz : (xs.drop d).length > 0 := by rw [List.length_drop]; simp at cap; omega
    cases e : xs.drop d with
    | nil => rw [e] at nz; simp at nz
    | cons y ys =>
      have hy : y ∈ xs := List.mem_of_mem_drop (i:=d) (by simp [e])
      refine ⟨y.2,col _ hy,?_,fun σ _ h => ⟨(h y hy).1,fun z hz => ⟨y,hy,(h y hy).2 z hz⟩⟩⟩
      simp [tops,sides,labels,List.take]
  | succ p ih =>
    cases d with
    | zero => omega
    | succ d =>
      cases xs with
      | nil => simp at cap
      | cons x xs =>
        rw [pow_succ,List.length_cons] at cap
        have pow := Nat.two_pow_pos p
        have sub : Column j xs := fun a ha => col _ (by simp [ha])
        have sub' : Column j (xs.drop (2^p-1)) :=
          fun a ha => sub _ (List.mem_of_mem_drop ha)
        obtain ⟨l,hl,ll,vl⟩ := ih d xs sub (by omega) (by omega)
        obtain ⟨r,hr,lr,vr⟩ := ih (d+1) (xs.drop (2^p-1)) sub' (by omega)
          (by rw [List.length_drop]; omega)
        refine ⟨node x.1 l r,.step hl hr,?_,?_⟩
        · rw [lab_node,ll,lr,show 2^(p+1)-1 = (2^p-1+(2^p-1))+1 by rw [pow_succ]; omega,
            List.take_succ_cons,List.take_add,List.drop_succ_cons,
            show 2^(p+1) = 2^p+2^p by rw [pow_succ]; omega,
            List.take_add (i:=2^p),List.drop_drop,List.drop_drop,
            show 2^p-1+(d+1) = d+2^p by omega,
            tops_cons,tops_append,sides_append,labels_add]
          ac_rfl
        · intro σ sort hd
          obtain ⟨big,tail⟩ := List.pairwise_cons.mp sort
          have h : Guarded σ xs := fun a ha => hd a (by simp [ha])
          obtain ⟨g,b⟩ := vl σ tail h
          obtain ⟨g',b'⟩ := vr σ tail.drop (fun a ha => h a (List.mem_of_mem_drop ha))
          have ub : ∀ z ∈ l.keys ++ r.keys, value σ z ≤ value σ x.1 := by
            intro z hz
            rcases List.mem_append.mp hz with hz|hz
            · obtain ⟨a,ha,le⟩ := b z hz
              exact le.trans (by simpa [earlier] using big a ha)
            · obtain ⟨a,ha,le⟩ := b' z hz
              exact le.trans (by simpa [earlier] using big a (List.mem_of_mem_drop ha))
          refine ⟨⟨g,g',ub⟩,fun z hz => ⟨x,by simp,?_⟩⟩
          rcases List.mem_cons.mp hz with rfl|hz
          · exact le_rfl
          · exact ub z hz

end HeapBounds.Repack
