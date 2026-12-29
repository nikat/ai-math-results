import HeapBounds.GuardProjection

/-!
# The six-key posterior below a held type-two seven

Once t is detached the two triples have freely interleaved orders.
The observed build fixes both of their maxima, while their leaf orders
are allowed to be arbitrary.
-/
namespace HeapBounds.HeldVisit.Posterior.Six
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open scoped Classical
noncomputable section

def before (d : Duo) (h : Log) :=
  withinSide (tag (below7 d.win)) (withoutKey d.win.root (withinSide (tag d.keys) h))

theorem preserve {d : Duo} {l r h : Log} {b : Ready}
    (win : Built l d.win) (alt : Built r d.alt)
    (fa : ∀ e ∈ h, e ∈ l ∨ e ∈ r ∨ e.left = d.win.root ∨ e.right = d.win.root ∨
      e.left ∈ b.keys)
    (dis : List.Disjoint d.keys b.keys) (cut : List.Disjoint (below7 d.win) d.alt.keys) :
    Separate d.win (before d h) := by
  intro lost e he x y
  obtain ⟨t,sel⟩ := List.mem_filter.mp he
  obtain ⟨j,_⟩ := List.mem_filter.mp t
  obtain ⟨m,left⟩ := List.mem_filter.mp j
  have sub : e.left ∈ below7 d.win := of_decide_eq_true sel
  rcases fa e m with a|a|a|a|a
  · exact win.sep lost e a x y
  · exact False.elim (cut sub (alt.uses e a).1)
  · exact False.elim (x a)
  · exact False.elim (y a)
  · exact False.elim (dis (of_decide_eq_true left) a)

theorem retained (a b : SevenInput) (v : Val) :
    ∃ d l, Executes (orientTwo a b) v l d ∧
    ∀ z r, Finished z r → List.Disjoint d.keys z.keys →
      List.Disjoint (below7 d.win) d.alt.keys → Separate d.win (before d (l++r)) := by
  obtain ⟨u,l,f,s,_⟩ := a.build v
  obtain ⟨w,r,g,t,_⟩ := b.build v
  let choose := fun (j m : Block) (k : Duo → Prog) =>
    greater j.root m.root (k ⟨j,m⟩) (k ⟨m,j⟩)
  by_cases win : v u.root > v w.root
  · have cmp : Executes (choose u w) v [⟨w.root,u.root,false⟩] ⟨u,w⟩ :=
      (Executes.ret _ _).gt win _
    refine ⟨_,_,f.seq (f := fun i k => b.make (fun j => choose i j k))
      (g.seq (f := choose u) cmp),?_⟩
    intro z q a dis cut
    apply preserve s t _ dis cut
    intro e he
    simp only [List.mem_append,List.mem_singleton] at he
    rcases he with (j|j|rfl)|j
    · exact .inl j
    · exact .inr (.inl j)
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr (a.uses _ j).1)))
  · have cmp : Executes (choose u w) v [⟨w.root,u.root,true⟩] ⟨w,u⟩ :=
      (Executes.ret _ _).le win _
    refine ⟨_,_,f.seq (f := fun i k => b.make (fun j => choose i j k))
      (g.seq (f := choose u) cmp),?_⟩
    intro z q a dis cut
    apply preserve t s _ dis cut
    intro e he
    simp only [List.mem_append,List.mem_singleton] at he
    rcases he with (j|j|rfl)|j
    · exact .inr (.inl j)
    · exact .inl j
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inr (a.uses _ j).1)))

variable {i : Inventory31} {v : Val} {h : Log} {z : Staged} {p : Prog}
    (e : Executes i.make v h z) (u : Prepared z h) (seen : Seen 31 p h)

include e u in
theorem sep : Separate z.held.win (before z.held h) := by
  obtain ⟨d,l,f,parts⟩ := retained i.a i.b v
  obtain ⟨b,r,g,ready,_⟩ := i.partner.build v
  let k := fun (m : Duo) (t : Staged → Prog) => i.partner.make (fun y => t ⟨i.x,i.y,m,y⟩)
  have q : Executes (k d) v r ⟨i.x,i.y,d,b⟩ :=
    ⟨fun j => g.out (fun y => j ⟨i.x,i.y,d,y⟩),fun j => g.log (fun y => j ⟨i.x,i.y,d,y⟩)⟩
  have run : Executes i.make v (l++r) ⟨i.x,i.y,d,b⟩ := f.seq (f := k) q
  have same := (trace_stop e (fun _ => .nil)).symm.trans (trace_stop run (fun _ => .nil))
  obtain ⟨rfl,rfl⟩ := unique_return e run (by rw [same])
  exact parts _ _ ready u.disjoint u.inner

def side (z : Staged) := tag z.held.win.first.keys

theorem nodup (u : Prepared z h) : z.held.win.keys.Nodup := by
  have nd := u.labels.symm.nodup List.nodup_range
  exact (List.nodup_append.mp
    (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).1).1

theorem separate (u : Prepared z h) :
    List.Disjoint z.held.win.first.keys z.held.win.other.keys := by
  intro j hj h'
  exact (List.nodup_append.mp (List.nodup_cons.mp (nodup u)).2).2.2 j hj j h' rfl

include e u in
theorem internal (lost : z.held.win.known = false) :
    Internal (side z) (before z.held h) := by
  intro t ht
  obtain ⟨_,ne⟩ := List.mem_filter.mp (List.mem_filter.mp ht).1
  simp only [Bool.and_eq_true,bne_iff_ne] at ne
  rcases sep e u lost t ht ne.1 ne.2 with l|r
  · exact (tag_on _ _ l.1).trans (tag_on _ _ l.2).symm
  · exact (tag_off (separate u) _ r.1).trans (tag_off (separate u) _ r.2).symm

def L (z : Staged) (h : Log) :=
  orders z.held.win.first.keys (withinSide (side z) (before z.held h))
def R (z : Staged) (h : Log) :=
  orders z.held.win.other.keys (withinSide (opposite (side z)) (before z.held h))

theorem left (z : Staged) (h : Log) : Family (side z) true 3 (L z h) :=
  orders_family _ (tag_on _) rfl

theorem right (u : Prepared z h) : Family (side z) false 3 (R z h) :=
  orders_family _ (tag_off (separate u)) rfl

include e in
theorem split (lost : z.held.win.known = false) :
    (u.frame seen).A = pool (L z h) (R z h) :=
  orders_split (tag_on _) (tag_off (separate u)) (internal e u lost)

include u seen in
theorem within {x y : ℕ} (a : Above (withinSide (tag z.held.keys) h) x y)
    (hx : x ∈ below7 z.held.win) : Above (before z.held h) x y := by
  have ne : x ≠ z.held.win.root := fun f =>
    (List.nodup_cons.mp (nodup u)).1 (f ▸ hx)
  obtain ⟨w,hw⟩ := (u.frame seen).existsOrders.1
  have hh : w.head? = some z.held.win.root := (u.frame seen).maxT _ hw
  cases w with
  | nil => simp at hh
  | cons j w =>
    simp at hh
    subst j
    have c := ((mem_orders _).mp hw).2
    exact (Partner.localize (Partner.trim a c ne) u.below (tag_on _ _ hx)).1

include e u seen in
theorem maxima (lost : z.held.win.known = false) :
    Top (L z h) z.held.win.first.root ∧ Top (R z h) z.held.win.other.root := by
  have part := internal e u lost
  constructor
  · apply top_of_paths
    intro j hj
    have a := u.held_part.first.l.cover.dominates j (List.mem_cons_of_mem _ hj)
    have m := within u seen a (List.mem_append_left _ List.mem_cons_self)
    exact (Partner.localize m part (tag_on _ _ List.mem_cons_self)).1
  · apply top_of_paths
    intro j hj
    have a := u.held_part.first.r.cover.dominates j (List.mem_cons_of_mem _ hj)
    have m := within u seen a (List.mem_append_right _ List.mem_cons_self)
    have part' : Internal (opposite (side z)) (before z.held h) := by
      intro t ht; simp only [opposite,part t ht]
    have off : opposite (side z) z.held.win.other.root = true := by
      unfold opposite side
      rw [tag_off (separate u) _ List.mem_cons_self]
      rfl
    exact (Partner.localize m part' off).1

theorem avoidL (u : Prepared z h) : Absent z.y 3 (L z h) := by
  have nd := (List.nodup_cons.mp (u.labels.symm.nodup List.nodup_range)).1
  apply orders_avoid _ _ rfl
  intro m
  exact nd (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_append_left _ m)))))

theorem avoidR (u : Prepared z h) : Absent z.y 3 (R z h) := by
  have nd := (List.nodup_cons.mp (u.labels.symm.nodup List.nodup_range)).1
  apply orders_avoid _ _ rfl
  intro m
  exact nd (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_append_right _ m)))))

include e in
def law (lost : z.held.win.known = false) :
    View (guard_tail (u.frame seen)) (addKey z.y (pool (L z h) (R z h))) :=
  (focusA _).transport (congrArg (addKey z.y) (split e u seen lost))

end
end HeapBounds.HeldVisit.Posterior.Six
#print axioms HeapBounds.HeldVisit.Posterior.Six.split
#print axioms HeapBounds.HeldVisit.Posterior.Six.maxima
#print axioms HeapBounds.HeldVisit.Posterior.Six.law
