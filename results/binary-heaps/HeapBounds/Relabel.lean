import HeapBounds.Model

/-!
Uniform restriction of rank assignments and transfer of comparison programs.
The restriction argument averages twice, once over all ambient permutations
and once over permutations of just the selected positions. No independence
between different subtrees is required.
-/
namespace HeapBounds
open HeapBounds.Tree Finset

/-- Restrict a global rank assignment to the image of a label embedding.
The local assignment records the number of smaller selected keys. -/
theorem relative_ranks {m n : ℕ} (e : Fin m ↪ Fin n) (σ : Ranks n) :
    ∃ τ : Ranks m, ∀ i j : Fin m,
      (τ i).val ≤ (τ j).val ↔ (σ (e i)).val ≤ (σ (e j)).val := by
  let f : Fin m → ℕ := fun i => (σ (e i)).val
  have inj : Function.Injective f := fun _ _ h => e.injective (σ.injective (Fin.ext h))
  let below := fun i : Fin m => univ.filter fun j => f j < f i
  have bound (i : Fin m) : (below i).card < m := by
    have sub : below i ⊂ univ := filter_ssubset.mpr ⟨i,mem_univ i,lt_irrefl _⟩
    simpa using card_lt_card sub
  let g : Fin m → Fin m := fun i => ⟨(below i).card,bound i⟩
  have mono (i j : Fin m) (h : f i < f j) : (g i).val < (g j).val := by
    apply card_lt_card (s := below i) (t := below j)
    apply (ssubset_iff_of_subset ?_).mpr
    · exact ⟨i,mem_filter.mpr ⟨mem_univ _, h⟩,
        fun hin => (lt_irrefl (f i)) (mem_filter.mp hin).2⟩
    · exact fun _ hx => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hx).2 h⟩
  have gi : Function.Injective g := by
    intro i j he
    apply inj
    rcases lt_trichotomy (f i) (f j) with h|h|h
    · exact False.elim ((ne_of_lt (mono i j h)) (congrArg Fin.val he))
    · exact h
    · exact False.elim ((ne_of_lt (mono j i h)) (congrArg Fin.val he.symm))
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi), ?_⟩
  intro i j
  change (g i).val ≤ (g j).val ↔ f i ≤ f j
  constructor
  · exact fun le => le_of_not_gt fun h => (not_lt_of_ge le) (mono j i h)
  · intro h
    rcases h.eq_or_lt with he|hlt
    · rw [inj he]
    · exact (mono i j hlt).le

/-- If a statistic depends only on the comparison order of a fixed subset,
its average over all ambient rank assignments is the uniform local average. -/
theorem uniform_restriction {m n : ℕ} (e : Fin m ↪ Fin n)
    (C : Ranks m → ℝ) (D : Ranks n → ℝ)
    (agree : ∀ (σ : Ranks n) (τ : Ranks m),
      (∀ i j, (τ i).val ≤ (τ j).val ↔ (σ (e i)).val ≤ (σ (e j)).val) →
      D σ = C τ) :
    (∑ σ, D σ) / (Fintype.card (Ranks n) : ℝ) =
    (∑ τ, C τ) / (Fintype.card (Ranks m) : ℝ) := by
  classical
  let a := Equiv.ofInjective e e.injective
  let extend : Ranks m → Ranks n := fun π => π.extendDomain a
  have ext (π : Ranks m) (i : Fin m) : extend π (e i) = e (π i) :=
    Equiv.Perm.extendDomain_apply_image π a i
  have row (σ : Ranks n) : (∑ π : Ranks m, D (σ * extend π)) = ∑ τ, C τ := by
    obtain ⟨τ,hτ⟩ := relative_ranks e σ
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft τ) C)
    refine sum_congr rfl (fun π _ => agree _ _ ?_)
    intro i j
    change ((τ * π) i).val ≤ ((τ * π) j).val ↔ _
    simp only [Equiv.Perm.mul_apply,ext]
    exact hτ (π i) (π j)
  have col (π : Ranks m) : (∑ σ : Ranks n, D (σ * extend π)) = ∑ σ, D σ :=
    Equiv.sum_comp (Equiv.mulRight (extend π)) D
  have double := sum_congr (s₁ := univ) rfl (fun σ _ => row σ)
  rw [sum_comm] at double
  simp only [col, sum_const,card_univ,nsmul_eq_mul] at double
  have hn : (0 : ℝ) < Fintype.card (Ranks n) := by exact_mod_cast Fintype.card_pos
  have hm : (0 : ℝ) < Fintype.card (Ranks m) := by exact_mod_cast Fintype.card_pos
  apply (div_eq_div_iff hn.ne' hm.ne').mpr
  simpa only [mul_comm] using double

/-- Apply the same renaming to every leaf output and every comparison. -/
def Tree.relabel (f : ℕ → ℕ) : Tree → Tree
  | nil => nil
  | node x l r => node (f x) (l.relabel f) (r.relabel f)

def Prog.relabel (f : ℕ → ℕ) : Prog → Prog
  | pure t => pure (t.relabel f)
  | cmp x y yes no => cmp (f x) (f y) (yes.relabel f) (no.relabel f)

theorem Tree.relabel_shape (u : Tree) (f : ℕ → ℕ) : (u.relabel f).shape = u.shape := by
  induction u <;> simp_all [relabel,shape]

theorem Tree.relabel_keys (u : Tree) (f : ℕ → ℕ) :
    (u.relabel f).keys = u.keys.map f := by
  induction u <;> simp_all [relabel,keys]

theorem Tree.relabel_heap (u : Tree) {f v w : ℕ → ℕ}
    (h : u.Heap v) (ord : ∀ i ∈ u.keys, ∀ j ∈ u.keys, v i ≤ v j ↔ w (f i) ≤ w (f j)) :
    (u.relabel f).Heap w := by
  induction u with
  | nil => trivial
  | node x l r hl hr =>
    rw [Heap] at h
    rw [relabel,Heap]
    have incl (i) (hi : i ∈ l.keys ++ r.keys) : i ∈ (node x l r).keys :=
      List.mem_cons.mpr (.inr hi)
    refine ⟨hl h.1 (fun i hi j hj => ord i (incl i (List.mem_append_left _ hi))
      j (incl j (List.mem_append_left _ hj))),
      hr h.2.1 (fun i hi j hj => ord i (incl i (List.mem_append_right _ hi))
        j (incl j (List.mem_append_right _ hj))),?_⟩
    intro i hi
    rw [relabel_keys,relabel_keys,← List.map_append,List.mem_map] at hi
    obtain ⟨j,hj,rfl⟩ := hi
    exact (ord j (incl j hj) x (by simp [keys])).mp (h.2.2 j hj)

/-- Only the comparisons reached on the original path require order
preservation. In particular there is no assumption about dead branches. -/
theorem Prog.relabel_path (p : Prog) {f v w : ℕ → ℕ} {s t : List ℕ}
    (used : p.Uses v s)
    (incl : ∀ i ∈ s, f i ∈ t)
    (ord : ∀ i ∈ s, ∀ j ∈ s, v i ≤ v j ↔ w (f i) ≤ w (f j)) :
    (p.relabel f).run w = (p.run v).relabel f ∧
    (p.relabel f).cost w = p.cost v ∧ (p.relabel f).Uses w t := by
  induction p with
  | pure u => exact ⟨rfl,rfl,trivial⟩
  | cmp x y a b ha hb =>
    rw [Uses] at used
    obtain ⟨hx,hy,tail⟩ := used
    have cmpEq : v x ≥ v y ↔ w (f x) ≥ w (f y) := ord y hy x hx
    by_cases h : v x ≥ v y
    · have h' := cmpEq.mp h
      rw [ite_eq_left h] at tail
      obtain ⟨r,c,u⟩ := ha tail
      simp only [relabel,run,cost,Uses,ite_eq_left h,ite_eq_left h',r,c]
      exact ⟨trivial,trivial,incl x hx,incl y hy,u⟩
    · have h' := mt cmpEq.mpr h
      rw [ite_eq_right h] at tail
      obtain ⟨r,c,u⟩ := hb tail
      simp only [relabel,run,cost,Uses,ite_eq_right h,ite_eq_right h',r,c]
      exact ⟨trivial,trivial,incl x hx,incl y hy,u⟩

theorem Perfect.same_shape {k : ℕ} {s t : Tree} (hs : Perfect k s) (ht : Perfect k t) :
    s.shape = t.shape := by
  induction hs generalizing t with
  | zero => cases ht; rfl
  | step _ _ hl hr =>
    cases ht with
    | step ht₁ ht₂ => simp only [shape, hl ht₁, hr ht₂]

/-- The extension to out-of-range labels is arbitrary. Such labels are
neither queried nor returned on any valid input to a good program. -/
def labelMap {m n : ℕ} (e : Fin m ↪ Fin n) (i : ℕ) : ℕ :=
  if hi : i < m then (e ⟨i,hi⟩).val else 0

theorem labelMap_apply {m n : ℕ} (e : Fin m ↪ Fin n) {i} (hi : i < m) :
    labelMap e i = (e ⟨i,hi⟩).val := by simp [labelMap,hi]

theorem labelMap_order {m n : ℕ} {e : Fin m ↪ Fin n} {σ : Ranks n} {τ : Ranks m}
    (ord : ∀ i j, (τ i).val ≤ (τ j).val ↔ (σ (e i)).val ≤ (σ (e j)).val)
    {x y : ℕ} (hx : x < m) (hy : y < m) :
    value τ x ≤ value τ y ↔ value σ (labelMap e x) ≤ value σ (labelMap e y) := by
  rw [labelMap_apply e hx,labelMap_apply e hy]
  simpa only [value, dite_eq_left hx, dite_eq_left hy, dite_eq_left (e ⟨x,hx⟩).isLt,
    dite_eq_left (e ⟨y,hy⟩).isLt,Fin.eta] using ord ⟨x,hx⟩ ⟨y,hy⟩

/-- Map a local position to the label at the corresponding preorder index.
With the same number of vertices, injectivity suffices for surjectivity. -/
theorem label_embedding {m n : ℕ} {s t : Tree} (fs : Fits m s) (ft : Fits n t)
    (hs : s.keys.length = m) (ht : t.keys.length = m) :
    ∃ e : Fin m ↪ Fin n, (s.keys.map (labelMap e)).Perm t.keys := by
  let e : Fin m ↪ Fin n := {
    toFun := fun i => ⟨t.keys.get (Fin.cast ht.symm i), ft.2 _ (List.get_mem _ _)⟩
    inj' := by
      intro i j hij
      apply Fin.cast_injective ht.symm
      exact ft.1.get_inj_iff.mp (congrArg Fin.val hij)
  }
  have nodup : (s.keys.map (labelMap e)).Nodup := by
    refine fs.1.map_on ?_
    intro i hi j hj eq
    rw [labelMap_apply e (fs.2 i hi),labelMap_apply e (fs.2 j hj)] at eq
    exact congrArg Fin.val (e.injective (Fin.ext eq))
  have sub : (s.keys.map (labelMap e)).toFinset ⊆ t.keys.toFinset := by
    intro i hi
    rw [List.mem_toFinset,List.mem_map] at hi
    obtain ⟨j,hj,rfl⟩ := hi
    rw [List.mem_toFinset,labelMap_apply e (fs.2 j hj)]
    exact List.get_mem _ _
  have eq := eq_of_subset_of_card_le sub (by
    rw [List.toFinset_card_of_nodup ft.1,List.toFinset_card_of_nodup nodup,
      List.length_map,hs,ht])
  refine ⟨e,(List.perm_ext_iff_of_nodup nodup ft.1).mpr ?_⟩
  intro i
  rw [← List.mem_toFinset,eq,List.mem_toFinset]

/-- Any fixed embedding which maps the source labels onto the target
labels transfers both correctness and the exact expected cost. -/
theorem relabel_good {m n : ℕ} {s t : Tree} {p : Prog} (fs : Fits m s)
    (shapeEq : s.shape = t.shape) (good : Good m s p) (e : Fin m ↪ Fin n)
    (hk : (s.keys.map (labelMap e)).Perm t.keys) :
    Good n t (p.relabel (labelMap e)) ∧ mean n (p.relabel (labelMap e)) = mean m p := by
  have incl (i) (hi : i ∈ s.keys) : labelMap e i ∈ t.keys :=
    hk.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩)
  have ordS (σ : Ranks n) (τ : Ranks m)
      (ord : ∀ i j, (τ i).val ≤ (τ j).val ↔ (σ (e i)).val ≤ (σ (e j)).val) :
      ∀ i ∈ s.keys, ∀ j ∈ s.keys,
      value τ i ≤ value τ j ↔ value σ (labelMap e i) ≤ value σ (labelMap e j) :=
    fun i hi j hj => labelMap_order ord (fs.2 i hi) (fs.2 j hj)
  constructor
  · intro σ
    obtain ⟨τ,ord⟩ := relative_ranks e σ
    obtain ⟨shape₀,keys₀,heap₀,used₀⟩ := good τ
    obtain ⟨runEq,_,uses⟩ := p.relabel_path used₀ incl (ordS σ τ ord)
    dsimp only
    rw [runEq,Tree.relabel_shape,Tree.relabel_keys]
    refine ⟨shape₀.trans shapeEq, (keys₀.map _).trans hk, ?_, uses⟩
    exact Tree.relabel_heap _ heap₀
      (fun i hi j hj => ordS σ τ ord i (keys₀.mem_iff.mp hi) j (keys₀.mem_iff.mp hj))
  · unfold mean
    apply uniform_restriction e
    intro σ τ ord
    have h := p.relabel_path (good τ).2.2.2 incl (ordS σ τ ord)
    exact congrArg Nat.cast h.2.1

theorem embed_perfect_eq {k n : ℕ} {s t : Tree} {p : Prog}
    (hs : Perfect k s) (ht : Perfect k t) (fs : Fits s.keys.length s)
    (ft : Fits n t) (good : Good s.keys.length s p) :
    ∃ q : Prog, Good n t q ∧ mean n q = mean s.keys.length p := by
  have len : t.keys.length = s.keys.length := Nat.add_right_cancel (ht.count.trans hs.count.symm)
  obtain ⟨e,hk⟩ := label_embedding fs ft rfl len
  exact ⟨_,relabel_good fs (hs.same_shape ht) good e hk⟩

theorem embed_perfect {k n : ℕ} {s t : Tree} {p : Prog}
    (hs : Perfect k s) (ht : Perfect k t) (fs : Fits s.keys.length s)
    (ft : Fits n t) (good : Good s.keys.length s p) :
    ∃ q : Prog, Good n t q ∧ mean n q ≤ mean s.keys.length p := by
  obtain ⟨q,hq,heq⟩ := embed_perfect_eq hs ht fs ft good
  exact ⟨q,hq,heq.le⟩

end HeapBounds

#print axioms HeapBounds.uniform_restriction
#print axioms HeapBounds.relabel_good
#print axioms HeapBounds.embed_perfect_eq
#print axioms HeapBounds.embed_perfect
