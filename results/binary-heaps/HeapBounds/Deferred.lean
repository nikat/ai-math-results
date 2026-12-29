import HeapBounds.HeldVisit

/-!
# Deferred comparisons and final settlement

A deferred seven has a root above all its keys. Its first triple has
one free key in the root position and an ordered pair of leaves. One
comparison suffices to make it an ordinary heap. Settlement of disjoint
deferred triples can be performed in either order.
-/
namespace HeapBounds.HeldVisit
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild
noncomputable section

namespace Heap

def descKeys : Heap → Word
  | .tip _ => []
  | .node _ _ a b => a.tree.keys ++ b.tree.keys

def keys (z : Heap) := z.root :: z.descKeys

theorem tree_keys (z : Heap) : z.tree.keys = z.keys := by cases z <;> rfl

theorem keys_node (x : ℕ) (m : Mark) (a b : Heap) :
    (node x m a b).keys = x :: (a.keys ++ b.keys) := by
  rw [← tree_keys a,← tree_keys b]
  rfl

theorem descKeys_node (x : ℕ) (m : Mark) (a b : Heap) :
    (node x m a b).descKeys = a.keys ++ b.keys := by
  rw [← tree_keys a,← tree_keys b]; rfl

theorem keys_set (x : ℕ) (z : Heap) : (z.set x).keys = x :: z.descKeys := by cases z <;> rfl

theorem mem (z : Heap) : z.root ∈ z.keys := List.mem_cons_self

theorem sub_l (x : ℕ) (m : Mark) (a b : Heap) : a.keys ⊆ (node x m a b).keys := by
  rw [keys_node]
  exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)

theorem sub_r (x : ℕ) (m : Mark) (a b : Heap) : b.keys ⊆ (node x m a b).keys := by
  rw [keys_node]
  exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)

end Heap

/-- Input without deferred positions. If directed, the winner is first. -/
inductive Plain (v : Val) : ℕ → Heap → Prop where
  | tip (i : ℕ) : Plain v 0 (.tip i)
  | node {a b : Heap} {x d : ℕ} {m : Mark} :
      Plain v d a → Plain v d b → v a.root ≤ v x → v b.root ≤ v x →
      (m = .U ∨ m = .D) → (m = .D → v b.root ≤ v a.root) →
      Plain v (d+1) (.node x m a b)

/-- The child of a Q node. Its root is the untouched leaf. -/
inductive Pending (v : Val) (r : ℕ) : Heap → Prop where
  | mk {f i j : ℕ} : v j ≤ v i → v i ≤ v r → v f ≤ v r →
      Pending v r (.node f .D (.tip i) (.tip j))

/-- The maximum just below the root, used by a retained guard. -/
def crown (v : Val) : Heap → ℕ
  | .tip i => v i
  | .node _ _ a b => max (v a.root) (v b.root)

theorem crown_set (v : Val) (b : Heap) (x : ℕ) (d : ℕ)
    (h : Plain v (d+1) b) : crown v (b.set x) = crown v b := by
  cases h
  rfl

theorem Plain.crown_le {v : Val} {a : Heap} {d : ℕ} (t : Plain v d a) :
    crown v a ≤ v a.root := by
  cases t with
  | tip => exact le_rfl
  | node _ _ l r _ _ => exact max_le l r

def openDirected : Heap → Prop
  | .tip _ => False
  | .node _ m _ _ => m = .D

theorem openDirected_set (x : ℕ) {t : Heap} (ok : openDirected t) :
    openDirected (t.set x) := by cases t <;> exact ok

/-- In an E node the guard is first and dominates the other child.
E0 records that the open side wins, E1 records that it loses. -/
def Recorded (v : Val) (depth : ℕ) (a b : Heap) : Mark → Prop
  | .U => True
  | .Q => False
  | .D => v b.root ≤ v a.root
  | .E0 => v b.root ≤ v a.root ∧ v b.root ≤ crown v a ∧ depth = 3 ∧ openDirected a
  | .E1 => v b.root ≤ v a.root ∧ crown v a ≤ v b.root ∧ depth = 3 ∧ openDirected a

/-- A heap with outstanding comparisons. E0 and E1 are already heap
ordered. Their extra information is unnecessary for final settlement. -/
inductive Valid (v : Val) : ℕ → Heap → Prop where
  | tip (x : ℕ) : Valid v 0 (.tip x)
  | node {a b : Heap} {x d : ℕ} {m : Mark} :
      Valid v d a → Valid v d b → v a.root ≤ v x → v b.root ≤ v x → Recorded v d a b m →
      Valid v (d+1) (.node x m a b)
  | due {x : ℕ} {a b : Heap} :
      Pending v x a → Valid v 1 b → v b.root ≤ v x → Valid v 2 (.node x .Q a b)

variable {v : Val} {d : ℕ} {a b : Heap} {x y : ℕ}

theorem Plain.valid (a : Plain v d b) : Valid v d b := by
  induction a with
  | tip => exact .tip _
  | node _ _ f g m h i j =>
    exact .node i j f g (by rcases m with rfl|rfl; exact True.intro; exact h rfl)

theorem Pending.bound (p : Pending v x a) (i : ℕ) (hi : i ∈ a.keys) : v i ≤ v x := by
  cases p with
  | mk a b c =>
    simp [Heap.keys,Heap.root,Heap.descKeys,Heap.tree,Tree.keys,leaf] at hi
    rcases hi with rfl|rfl|rfl
    · exact c
    · exact b
    · exact a.trans b

theorem Valid.bound (p : Valid v d a) : ∀ i ∈ a.keys, v i ≤ v a.root := by
  induction p with
  | tip =>
    intro i hi
    exact le_of_eq (congrArg v (List.mem_singleton.mp hi))
  | node _ _ f g _ i j =>
    intro u hu
    rw [Heap.keys_node,List.mem_cons,List.mem_append] at hu
    rcases hu with rfl|h|h
    · exact le_rfl
    · exact (i _ h).trans f
    · exact (j _ h).trans g
  | due a _ h j =>
    intro u hu
    rw [Heap.keys_node,List.mem_cons,List.mem_append] at hu
    rcases hu with rfl|m|m
    · exact le_rfl
    · exact a.bound _ m
    · exact (j _ m).trans h

/-- Only a Q node asks an additional question. -/
def payTriple : Heap → Prog
  | .node free _ (.tip i) (.tip j) =>
      greater free i (.pure (Tree.node free (leaf i) (leaf j)))
        (.pure (Tree.node i (leaf free) (leaf j)))
  | a => .pure a.tree

def repair : Heap → Prog
  | .tip i => .pure (leaf i)
  | .node x m a b =>
    (if m = .Q then payTriple a else repair a).bind fun l =>
    (repair b).bind fun r => .pure (.node x l r)

def debt : Heap → ℕ
  | .tip _ => 0
  | .node _ m a b => (if m = .Q then 1 else debt a) + debt b

/-- Settlement can be attached to any continuation preserving the
original set of labels. -/
structure Repaired (v : Val) (d : ℕ) (a : Heap) (p : Prog) (n : ℕ) : Prop where
  shape : Perfect (d+1) (p.run v)
  keys : (p.run v).keys.Perm a.keys
  good : (p.run v).Heap v
  uses : p.Uses v a.keys
  cost : p.cost v = n

theorem pay_pending (p : Pending v x a) : Repaired v 1 a (payTriple a) 1 := by
  cases p with
  | @mk f i j ji _ _ =>
    by_cases win : v f > v i
    · constructor
      · rw [payTriple,greater_run,ite_eq_left win,Prog.run]
        exact .step (.step .zero .zero) (.step .zero .zero)
      · rw [payTriple,greater_run,ite_eq_left win,Prog.run]; exact .rfl
      · rw [payTriple,greater_run,ite_eq_left win,Prog.run]
        simp [Tree.Heap,leaf,Tree.keys,win.le,ji.trans win.le]
      · simp [payTriple,greater,Prog.Uses,Heap.keys,Heap.descKeys,Heap.root,Heap.tree,leaf,Tree.keys]
      · simp [payTriple,greater_cost,Prog.cost]
    · have u := le_of_not_gt win
      constructor
      · rw [payTriple,greater_run,ite_eq_right win,Prog.run]
        exact .step (.step .zero .zero) (.step .zero .zero)
      · rw [payTriple,greater_run,ite_eq_right win,Prog.run]; exact .swap _ _ _
      · rw [payTriple,greater_run,ite_eq_right win,Prog.run]
        simp [Tree.Heap,leaf,Tree.keys,u,ji]
      · simp [payTriple,greater,Prog.Uses,Heap.keys,Heap.descKeys,Heap.root,Heap.tree,leaf,Tree.keys]
      · simp [payTriple,greater_cost,Prog.cost]

theorem join_repair {p q : Prog} {n l : ℕ} {m : Mark}
    (u : Repaired v d a p n) (w : Repaired v d b q l)
    (top : ∀ i ∈ a.keys ++ b.keys, v i ≤ v x) :
    Repaired v (d+1) (.node x m a b)
      (p.bind fun r => q.bind fun s => .pure (.node x r s)) (n+l) := by
  constructor
  · simp only [Prog.run_bind,Prog.run]
    exact .step u.shape w.shape
  · simp only [Prog.run_bind,Prog.run,Tree.keys,Heap.keys_node]
    exact (u.keys.append w.keys).cons _
  · simp only [Prog.run_bind,Prog.run,Tree.Heap]
    exact ⟨u.good,w.good,fun _ hi => top _ ((u.keys.append w.keys).mem_iff.mp hi)⟩
  · apply Prog.uses_bind _ _ _ _ (Prog.uses_mono _ _ _ _ u.uses (Heap.sub_l _ _ _ _))
    apply Prog.uses_bind _ _ _ _ (Prog.uses_mono _ _ _ _ w.uses (Heap.sub_r _ _ _ _))
    trivial
  · simp only [Prog.cost_bind,Prog.cost,u.cost,w.cost,add_zero]

theorem settlement (p : Valid v d a) : Repaired v d a (repair a) (debt a) := by
  induction p with
  | tip => exact ⟨.step .zero .zero,.rfl,by simp [repair,Prog.run,leaf,Tree.Heap,Tree.keys],
      trivial,rfl⟩
  | @node a b x d m u w f g valid i j =>
    have ne : m ≠ .Q := by intro e; subst m; exact valid
    rw [debt,repair,ite_eq_right ne,ite_eq_right ne]
    apply join_repair i j
    intro z hz
    exact (List.mem_append.mp hz).elim
      (fun h => (u.bound _ h).trans f) (fun h => (w.bound _ h).trans g)
  | due pending w g j =>
    simp only [debt,repair,ite_true]
    apply join_repair (pay_pending pending) j
    intro z hz
    exact (List.mem_append.mp hz).elim (pending.bound _) (fun h => (w.bound _ h).trans g)

end
end HeapBounds.HeldVisit
#print axioms HeapBounds.HeldVisit.settlement
