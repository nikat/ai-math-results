import Std

namespace HeapBounds

inductive Tree where
  | nil
  | node (x : Nat) (l r : Tree)
  deriving Repr

def Tree.keys : Tree → List Nat
  | .nil => []
  | .node x l r => x :: (l.keys ++ r.keys)

def Tree.ht : Tree → Nat
  | .nil => 0
  | .node _ l r => max l.ht r.ht + 1

def Tree.shape : Tree → Tree
  | .nil => .nil
  | .node _ l r => .node 0 l.shape r.shape

def Tree.Heap (v : Nat → Nat) : Tree → Prop
  | .nil => True
  | .node x l r =>
    l.Heap v ∧ r.Heap v ∧ (∀ y ∈ l.keys ++ r.keys, v y ≤ v x)

inductive Prog where
  | pure (t : Tree)
  | cmp (x y : Nat) (yes no : Prog)

def Prog.run (p : Prog) (v : Nat → Nat) : Tree :=
  match p with
  | .pure t => t
  | .cmp x y yes no => if v x ≥ v y then yes.run v else no.run v

def Prog.cost (p : Prog) (v : Nat → Nat) : Nat :=
  match p with
  | .pure _ => 0
  | .cmp x y yes no => 1 + if v x ≥ v y then yes.cost v else no.cost v

def Prog.bind (p : Prog) (f : Tree → Prog) : Prog :=
  match p with
  | .pure t => f t
  | .cmp x y yes no => .cmp x y (yes.bind f) (no.bind f)

def Prog.Uses (p : Prog) (v : Nat → Nat) (s : List Nat) : Prop :=
  match p with
  | .pure _ => True
  | .cmp x y yes no =>
    x ∈ s ∧ y ∈ s ∧ (if v x ≥ v y then yes.Uses v s else no.Uses v s)

namespace Prog

@[simp] theorem run_bind (p : Prog) (f : Tree → Prog) (v : Nat → Nat) :
    (p.bind f).run v = (f (p.run v)).run v := by
  induction p with
  | pure t => rfl
  | cmp x y p q hp hq => by_cases h : v x ≥ v y <;> simp [bind, run, h, hp, hq]

@[simp] theorem cost_bind (p : Prog) (f : Tree → Prog) (v : Nat → Nat) :
    (p.bind f).cost v = p.cost v + (f (p.run v)).cost v := by
  induction p with
  | pure t => simp [bind, run, cost]
  | cmp x y p q hp hq =>
    by_cases h : v x ≥ v y <;> simp [bind, run, cost, h, hp, hq, Nat.add_assoc]

theorem uses_bind (p : Prog) (f : Tree → Prog) (v : Nat → Nat) (s : List Nat)
    (h : p.Uses v s) (k : (f (p.run v)).Uses v s) : (p.bind f).Uses v s := by
  induction p with
  | pure t => exact k
  | cmp x y p q hp hq =>
    by_cases b : v x ≥ v y
    · simp [Uses, bind, run, b] at h k ⊢
      exact ⟨h.1,h.2.1,hp h.2.2 k⟩
    · simp [Uses, bind, run, b] at h k ⊢
      exact ⟨h.1,h.2.1,hq h.2.2 k⟩

theorem uses_mono (p : Prog) (v : Nat → Nat) (s t : List Nat)
    (h : p.Uses v s) (sub : s ⊆ t) : p.Uses v t := by
  induction p with
  | pure _ => trivial
  | cmp x y p q hp hq =>
    by_cases b : v x ≥ v y
    · simp [Uses, b] at h ⊢
      exact ⟨sub h.1, sub h.2.1, hp h.2.2⟩
    · simp [Uses, b] at h ⊢
      exact ⟨sub h.1, sub h.2.1, hq h.2.2⟩

end Prog

open Tree Prog

def merge (x : Nat) (l r : Tree) : Prog :=
  match l, r with
  | .nil, .nil => .pure (.node x .nil .nil)
  | .node a u w, .nil =>
    .cmp x a (.pure (.node x l r))
      ((merge x u w).bind fun t => .pure (.node a t .nil))
  | .nil, .node b u w =>
    .cmp x b (.pure (.node x l r))
      ((merge x u w).bind fun t => .pure (.node b .nil t))
  | .node a u w, .node b s t =>
    .cmp a b
      (.cmp x a (.pure (.node x l r))
        ((merge x u w).bind fun z => .pure (.node a z r)))
      (.cmp x b (.pure (.node x l r))
        ((merge x s t).bind fun z => .pure (.node b l z)))
termination_by max l.ht r.ht
decreasing_by all_goals simp [Tree.ht] <;> omega


private def Dominates (v : Nat → Nat) (x : Nat) (t : Tree) : Prop :=
  ∀ y ∈ t.keys, v y ≤ v x

private theorem emptyDom (v : Nat → Nat) (x : Nat) : Dominates v x nil := by
  simp [Dominates, keys]

private theorem nodeDom {v : Nat → Nat} {x a : Nat} {u w : Tree}
    (h : (node a u w).Heap v) (hax : v a ≤ v x) :
    Dominates v x (node a u w) := by
  rw [Tree.Heap] at h
  intro y hy
  rw [keys, List.mem_cons] at hy
  rcases hy with e | e
  · exact e ▸ hax
  · exact Nat.le_trans (h.2.2 y e) hax

private def Post (x : Nat) (l r : Tree) (v : Nat → Nat) (out : Tree) (c : Nat) : Prop :=
  out.shape = (node x l r).shape ∧
  out.keys.Perm (node x l r).keys ∧ out.Heap v ∧ c ≤ 2 * (node x l r).ht

private theorem stay {x c : Nat} {l r : Tree} {v : Nat → Nat}
    (hl : l.Heap v) (hr : r.Heap v) (dl : Dominates v x l) (dr : Dominates v x r)
    (hc : c ≤ 2) : Post x l r v (node x l r) c := by
  refine ⟨rfl, List.Perm.refl _, ?_, ?_⟩
  · rw [Tree.Heap]
    refine ⟨hl, hr, ?_⟩
    intro y hy
    rcases List.mem_append.mp hy with e | e
    · exact dl y e
    · exact dr y e
  · rw [ht]
    omega

private theorem downL {x a c d : Nat} {u w r z : Tree} {v : Nat → Nat}
    (hl : (node a u w).Heap v) (hr : r.Heap v)
    (xa : v x ≤ v a) (dr : Dominates v a r)
    (sub : Post x u w v z c) (hc : d ≤ c + 2) :
    Post x (node a u w) r v (node a z r) d := by
  rcases sub with ⟨hs,hp,hh,hc'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [shape, hs]
  · exact (List.Perm.cons a (hp.append_right r.keys)).trans
      (List.Perm.swap x a ((u.keys ++ w.keys) ++ r.keys))
  · rw [Tree.Heap] at hl ⊢
    refine ⟨hh, hr, ?_⟩
    intro y hy
    rcases List.mem_append.mp hy with e | e
    · have mem := hp.mem_iff.mp e
      rw [keys, List.mem_cons] at mem
      rcases mem with rfl | m
      · exact xa
      · exact hl.2.2 y m
    · exact dr y e
  · simp only [ht] at hc' ⊢
    omega

private theorem downR {x b c d : Nat} {l s t z : Tree} {v : Nat → Nat}
    (hl : l.Heap v) (hr : (node b s t).Heap v)
    (xb : v x ≤ v b) (dl : Dominates v b l)
    (sub : Post x s t v z c) (hc : d ≤ c + 2) :
    Post x l (node b s t) v (node b l z) d := by
  rcases sub with ⟨hs,hp,hh,hc'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [shape, hs]
  · have aux : (l.keys ++ z.keys).Perm (x :: l.keys ++ (s.keys ++ t.keys)) :=
      (List.Perm.append_left l.keys hp).trans List.perm_middle
    exact (List.Perm.cons b aux).trans
      ((List.Perm.swap x b (l.keys ++ (s.keys ++ t.keys))).trans
        (List.Perm.cons x List.perm_middle.symm))
  · rw [Tree.Heap] at hr ⊢
    refine ⟨hl, hh, ?_⟩
    intro y hy
    rcases List.mem_append.mp hy with e | e
    · exact dl y e
    · have mem := hp.mem_iff.mp e
      rw [keys, List.mem_cons] at mem
      rcases mem with rfl | m
      · exact xb
      · exact hr.2.2 y m
  · simp only [ht] at hc' ⊢
    omega

theorem merge_spec (x : Nat) (l r : Tree) (v : Nat → Nat)
    (hl : l.Heap v) (hr : r.Heap v) :
    ((merge x l r).run v).shape = (node x l r).shape ∧
    ((merge x l r).run v).keys.Perm (node x l r).keys ∧
    ((merge x l r).run v).Heap v ∧ (merge x l r).cost v ≤ 2 * (node x l r).ht := by
  change Post x l r v ((merge x l r).run v) ((merge x l r).cost v)
  induction l, r using merge.induct with
  | case1 =>
    rw [merge]
    exact stay hl hr (emptyDom _ _) (emptyDom _ _) (by simp [cost])
  | case2 a u w ih =>
    have child := hl
    rw [Heap] at child
    rw [merge]
    by_cases h : v x ≥ v a
    · simp only [run, cost, h, ite_true]
      exact stay hl hr (nodeDom hl h) (emptyDom _ _) (by decide)
    · simp only [run, cost, h, ite_false, cost_bind, run_bind]
      exact downL hl hr (by omega) (emptyDom _ _) (ih child.1 child.2.1) (by omega)
  | case3 b u w ih =>
    have child := hr
    rw [Heap] at child
    rw [merge]
    by_cases h : v x ≥ v b
    · simp only [run, cost, h, ite_true]
      exact stay hl hr (emptyDom _ _) (nodeDom hr h) (by decide)
    · simp only [run, cost, h, ite_false, cost_bind, run_bind]
      exact downR hl hr (by omega) (emptyDom _ _) (ih child.1 child.2.1) (by omega)
  | case4 a u w b s t ihl ihr =>
    rw [merge]
    by_cases ab : v a ≥ v b
    · by_cases h : v x ≥ v a
      · simp only [run, cost, h, ab, ite_true]
        exact stay hl hr (nodeDom hl h) (nodeDom hr (by omega)) (by decide)
      · have child := hl
        rw [Heap] at child
        simp only [run, cost, h, ab, ite_true, ite_false, cost_bind, run_bind]
        exact downL hl hr (by omega) (nodeDom hr ab) (ihl child.1 child.2.1) (by omega)
    · by_cases h : v x ≥ v b
      · simp only [run, cost, h, ab, ite_true, ite_false]
        exact stay hl hr (nodeDom hl (by omega)) (nodeDom hr h) (by decide)
      · have child := hr
        rw [Heap] at child
        simp only [run, cost, h, ab, ite_false, cost_bind, run_bind]
        exact downR hl hr (by omega) (nodeDom hl (by omega)) (ihr child.1 child.2.1) (by omega)

private theorem cmpSafe {x y : Nat} {p q : Prog} {v : Nat → Nat} {s : List Nat}
    (hx : x ∈ s) (hy : y ∈ s) (hp : p.Uses v s) (hq : q.Uses v s) :
    (Prog.cmp x y p q).Uses v s := by
  rw [Uses]
  exact ⟨hx, hy, by split <;> assumption⟩

private theorem nodeInputs {a : Nat} {u w : Tree} {s : List Nat}
    (h : (node a u w).keys ⊆ s) : a ∈ s ∧ u.keys ⊆ s ∧ w.keys ⊆ s := by
  rw [keys] at h
  refine ⟨h (by simp), ?_, ?_⟩
  · intro y hy
    exact h (by simp [hy])
  · intro y hy
    exact h (by simp [hy])

theorem merge_uses_aux (x : Nat) (l r : Tree) (v : Nat → Nat) (s : List Nat)
    (hx : x ∈ s) (hl : l.keys ⊆ s) (hr : r.keys ⊆ s) :
    (merge x l r).Uses v s := by
  induction l, r using merge.induct with
  | case1 =>
    rw [merge]
    trivial
  | case2 a u w ih =>
    obtain ⟨ha,hu,hw⟩ := nodeInputs hl
    rw [merge]
    exact cmpSafe hx ha (by trivial) (uses_bind _ _ _ _ (ih hu hw) (by trivial))
  | case3 b u w ih =>
    obtain ⟨hb,hu,hw⟩ := nodeInputs hr
    rw [merge]
    exact cmpSafe hx hb (by trivial) (uses_bind _ _ _ _ (ih hu hw) (by trivial))
  | case4 a u w b y z ihl ihr =>
    obtain ⟨ha,hu,hw⟩ := nodeInputs hl
    obtain ⟨hb,hy,hz⟩ := nodeInputs hr
    rw [merge]
    exact cmpSafe ha hb
      (cmpSafe hx ha (by trivial) (uses_bind _ _ _ _ (ihl hu hw) (by trivial)))
      (cmpSafe hx hb (by trivial) (uses_bind _ _ _ _ (ihr hy hz) (by trivial)))

theorem merge_uses (x : Nat) (l r : Tree) (v : Nat → Nat)
    (_hl : l.Heap v) (_hr : r.Heap v) :
    (merge x l r).Uses v (node x l r).keys := by
  obtain ⟨hx,hl,hr⟩ := nodeInputs (List.Subset.refl (node x l r).keys)
  exact merge_uses_aux _ _ _ _ _ hx hl hr

end HeapBounds
