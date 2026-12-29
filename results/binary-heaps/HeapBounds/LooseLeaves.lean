import HeapBounds.PartnerProjection

/-!
# Leaf information left by a real type-two seven

All observations made by the build involve one of its three internal
nodes. Thus removing the seven root and one child root leaves no
observation on that child's two leaves. This matters for the delayed
branch, since it tests only one of the two leaves.
-/
namespace HeapBounds.HeldVisit.Posterior.Six
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.OrdinaryFifteen (put7 down7)
open scoped Classical
noncomputable section

def touch (x : ℕ) (e : Obs) := e.left = x ∨ e.right = x

def central (w : Block) (e : Obs) :=
  touch w.root e ∨ touch w.first.root e ∨ touch w.other.root e

def tri (a : Triple) (e : Obs) :=
  touch a.root e ∨ (a.known ∧ touch a.first e)

theorem tri_run (v : Val) (x a b : ℕ) :
    ∃ t l, Executes (make3 x a b) v l t ∧ ∀ e ∈ l, tri t e := by
  by_cases first : v a > v b
  · by_cases win : v x > v a
    · exact ⟨⟨x,a,b,true⟩,_,((Executes.ret _ v).gt win _).gt first _,by simp [tri,touch]⟩
    · exact ⟨⟨a,x,b,false⟩,_,((Executes.ret _ v).le win _).gt first _,by simp [tri,touch]⟩
  · by_cases win : v x > v b
    · exact ⟨⟨x,b,a,true⟩,_,((Executes.ret _ v).gt win _).le first _,by simp [tri,touch]⟩
    · exact ⟨⟨b,x,a,false⟩,_,((Executes.ret _ v).le win _).le first _,by simp [tri,touch]⟩

def rebuilt (a b : Triple) (w : Block) (l : Log) :=
  kind w = 2 → ∀ e, e ∈ l ∨ tri a e ∨ tri b e ∨ touch a.root e → central w e

theorem put_run (v : Val) (x i j : ℕ) (a b : Triple) (top : a.known → a.first = i)
    (extra : Log) (t : ∀ e ∈ extra, touch i e) :
    ∃ w l, Executes (put7 x i j a b) v l w ∧ rebuilt a b w (extra ++ l) := by
  let c := 6 + (!a.known).toNat
  by_cases high : v x > v i
  · by_cases win : v x > v a.root
    · refine ⟨⟨x,⟨a.root,i,j,true⟩,b,true,c+1⟩,_,
        ((Executes.ret _ v).gt win _).gt high _,?_⟩
      intro h
      cases k : b.known <;> simp [kind,k] at h
    · refine ⟨⟨a.root,⟨x,i,j,true⟩,b,false,c+1⟩,_,
        ((Executes.ret _ v).le win _).gt high _,?_⟩
      intro h
      cases k : b.known <;> simp [kind,k] at h
  · refine ⟨⟨a.root,⟨i,x,j,false⟩,b,false,c⟩,_,(Executes.ret _ v).le high _,?_⟩
    intro h e he
    have loose := (UpperT.two _ h).2.2
    change touch a.root e ∨ touch i e ∨ touch b.root e
    rcases he with sub|f|f|f
    · rcases List.mem_append.mp sub with u|u
      · exact .inr (.inl (t _ u))
      · rw [List.mem_singleton] at u
        subst e
        exact .inr (.inl (.inl rfl))
    · rcases f with p|⟨d,q⟩
      · exact .inl p
      · rw [top d] at q
        exact .inr (.inl q)
    · rcases f with p|⟨d,_⟩
      · exact .inr (.inr p)
      · exact False.elim (Bool.noConfusion (d.symm.trans loose))
    · exact .inl f

theorem down_run (v : Val) (x : ℕ) (a b : Triple) :
    ∃ w l, Executes (fun k => down7 x a b k) v l w ∧ rebuilt a b w l := by
  by_cases known : a.known
  · obtain ⟨w,l,r,m⟩ := put_run v x a.first a.other a b (fun _ => rfl) [] (by simp)
    exact ⟨w,l,by simpa only [down7,known,ite_true] using r,m⟩
  · simp only [down7,known]
    by_cases win : v a.first > v a.other
    · obtain ⟨w,l,r,m⟩ := put_run v x a.first a.other a b (fun _ => rfl)
        [⟨a.other,a.first,false⟩] (by simp [touch])
      exact ⟨w,_,r.gt win _,m⟩
    · obtain ⟨w,l,r,m⟩ := put_run v x a.other a.first a b (by simp [known])
        [⟨a.other,a.first,true⟩] (by simp [touch])
      exact ⟨w,_,r.le win _,m⟩

theorem central_build (v : Val) (s : SevenInput) :
    ∃ z h, Executes s.make v h z ∧ (kind z = 2 → ∀ e ∈ h, central z e) := by
  obtain ⟨a,l,f,fa⟩ := tri_run v s.a s.i s.j
  obtain ⟨b,r,g,gb⟩ := tri_run v s.b s.s s.t
  let next := fun (i j : Triple) (k : Block → Prog) => greater i.root j.root
    (down7 s.x i j k) (down7 s.x j i k)
  by_cases win : v a.root > v b.root
  · obtain ⟨z,h,u,t⟩ := down_run v s.x a b
    have step : Executes (next a b) v (⟨b.root,a.root,false⟩::h) z := u.gt win _
    refine ⟨z,_,f.seq (f := fun a k => make3 s.b s.s s.t (fun b => next a b k))
      (g.seq (f := next a) step),?_⟩
    intro k e he
    apply t k
    simp only [List.mem_append,List.mem_cons] at he
    rcases he with m|m|rfl|m
    · exact .inr (.inl (fa _ m))
    · exact .inr (.inr (.inl (gb _ m)))
    · exact .inr (.inr (.inr (.inr rfl)))
    · exact .inl m
  · obtain ⟨z,h,u,t⟩ := down_run v s.x b a
    have step : Executes (next a b) v (⟨b.root,a.root,true⟩::h) z := u.le win _
    refine ⟨z,_,f.seq (f := fun a k => make3 s.b s.s s.t (fun b => next a b k))
      (g.seq (f := next a) step),?_⟩
    intro k e he
    apply t k
    simp only [List.mem_append,List.mem_cons] at he
    rcases he with m|m|rfl|m
    · exact .inr (.inr (.inl (fa _ m)))
    · exact .inr (.inl (gb _ m))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inl m

theorem retain_leaf {d : Duo} {l r h : Log} {b : Ready}
    (win : kind d.win = 2 → ∀ e ∈ l, central d.win e) (alt : Built r d.alt)
    (fa : ∀ e ∈ h, e ∈ l ∨ e ∈ r ∨ e.left = d.win.root ∨ e.right = d.win.root ∨
      e.left ∈ b.keys)
    (dis : List.Disjoint d.keys b.keys) (cut : List.Disjoint (below7 d.win) d.alt.keys) :
    kind d.win = 2 → ∀ e ∈ before d h, central d.win e := by
  intro lost e he
  obtain ⟨t,sel⟩ := List.mem_filter.mp he
  obtain ⟨j,_⟩ := List.mem_filter.mp t
  obtain ⟨m,left⟩ := List.mem_filter.mp j
  have sub : e.left ∈ below7 d.win := of_decide_eq_true sel
  rcases fa e m with a|a|a|a|a
  · exact win lost e a
  · exact False.elim (cut sub (alt.uses e a).1)
  · exact .inl (.inl a)
  · exact .inl (.inr a)
  · exact False.elim (dis (of_decide_eq_true left) a)

theorem leaves (a b : SevenInput) (v : Val) :
    ∃ d l, Executes (orientTwo a b) v l d ∧
    ∀ z r, Finished z r → List.Disjoint d.keys z.keys →
      List.Disjoint (below7 d.win) d.alt.keys → (kind d.win = 2 → ∀ e ∈ before d (l++r), central d.win e) := by
  obtain ⟨u,l,f,s,_⟩ := a.build v
  obtain ⟨w,r,g,t,_⟩ := b.build v
  have strong {j : SevenInput} {l : Log} {a : Block} (run : Executes j.make v l a) :
      kind a = 2 → ∀ e ∈ l, central a e := by
    obtain ⟨q,r,rn,o⟩ := central_build v j
    have same := (trace_stop run (fun _ => .nil)).symm.trans (trace_stop rn (fun _ => .nil))
    obtain ⟨rfl,rfl⟩ := unique_return run rn (by rw [same])
    exact o
  let choose := fun (j m : Block) (k : Duo → Prog) =>
    greater j.root m.root (k ⟨j,m⟩) (k ⟨m,j⟩)
  by_cases win : v u.root > v w.root
  · have cmp : Executes (choose u w) v [⟨w.root,u.root,false⟩] ⟨u,w⟩ :=
      (Executes.ret _ _).gt win _
    refine ⟨_,_,f.seq (f := fun i k => b.make (fun j => choose i j k))
      (g.seq (f := choose u) cmp),?_⟩
    intro z q a dis cut
    apply retain_leaf (strong f) t _ dis cut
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
    apply retain_leaf (strong g) s _ dis cut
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
theorem leaf_info : kind z.held.win = 2 → ∀ t ∈ before z.held h, central z.held.win t := by
  obtain ⟨d,l,f,parts⟩ := leaves i.a i.b v
  obtain ⟨b,r,g,ready,_⟩ := i.partner.build v
  let k := fun (m : Duo) (t : Staged → Prog) => i.partner.make (fun y => t ⟨i.x,i.y,m,y⟩)
  have q : Executes (k d) v r ⟨i.x,i.y,d,b⟩ :=
    ⟨fun j => g.out (fun y => j ⟨i.x,i.y,d,y⟩),fun j => g.log (fun y => j ⟨i.x,i.y,d,y⟩)⟩
  have run : Executes i.make v (l++r) ⟨i.x,i.y,d,b⟩ := f.seq (f := k) q
  have same := (trace_stop e (fun _ => .nil)).symm.trans (trace_stop run (fun _ => .nil))
  obtain ⟨rfl,rfl⟩ := unique_return e run (by rw [same])
  exact parts _ _ ready u.disjoint u.inner

include e u in
theorem free_sides (k : kind z.held.win = 2) :
    withoutKey z.held.win.first.root (withinSide (side z) (before z.held h)) = [] ∧
    withoutKey z.held.win.other.root (withinSide (opposite (side z)) (before z.held h)) = [] := by
  have lost := (UpperT.two _ k).1
  have last (t : Obs) (ht : t ∈ before z.held h) :
      (t.left ∈ z.held.win.first.keys ∧ t.right ∈ z.held.win.first.keys ∧
        touch z.held.win.first.root t) ∨
      (t.left ∈ z.held.win.other.keys ∧ t.right ∈ z.held.win.other.keys ∧
        touch z.held.win.other.root t) := by
    obtain ⟨_,ne⟩ := List.mem_filter.mp (List.mem_filter.mp ht).1
    simp only [Bool.and_eq_true,bne_iff_ne] at ne
    have rem := sep e u lost t ht ne.1 ne.2
    have c := leaf_info e u k t ht
    rcases c with (a|a)|a|a
    · exact False.elim (ne.1 a)
    · exact False.elim (ne.2 a)
    · rcases rem with l|r
      · exact .inl ⟨l.1,l.2,a⟩
      rcases a with a|a
      · exact False.elim (separate u (a.symm ▸ List.mem_cons_self) r.1)
      · exact False.elim (separate u (a.symm ▸ List.mem_cons_self) r.2)
    · rcases rem with l|r
      · rcases a with a|a
        · exact False.elim (separate u l.1 (a.symm ▸ List.mem_cons_self))
        · exact False.elim (separate u l.2 (a.symm ▸ List.mem_cons_self))
      exact .inr ⟨r.1,r.2,a⟩
  constructor
  · apply List.filter_eq_nil_iff.mpr
    intro t ht
    obtain ⟨mem,l⟩ := List.mem_filter.mp ht
    rcases last t mem with a|a
    · rcases a.2.2 with j|j <;> simp [j]
    · exact False.elim (separate u (of_decide_eq_true l) a.1)
  · apply List.filter_eq_nil_iff.mpr
    intro t ht
    obtain ⟨mem,l⟩ := List.mem_filter.mp ht
    rcases last t mem with a|a
    · simp [opposite,side,tag_on _ _ a.1] at l
    · rcases a.2.2 with j|j <;> simp [j]

def leafPair (a : Triple) := orders [a.first,a.other] []

include e u seen in
theorem free_orders (k : kind z.held.win = 2) (a : (L z h).Nonempty) (b : (R z h).Nonempty) :
    residual (L z h) z.held.win.first.root = leafPair z.held.win.first ∧
    residual (R z h) z.held.win.other.root = leafPair z.held.win.other := by
  obtain ⟨ha,hb⟩ := maxima e u seen (UpperT.two _ k).1
  obtain ⟨l,r⟩ := free_sides e u k
  constructor
  · exact (orders_remove a ha rfl).trans (congrArg (orders _) l)
  · exact (orders_remove b hb rfl).trans (congrArg (orders _) r)

theorem leaf_half {s : Sample} {a : Triple} {y : ℕ} (v : View s (addKey y (leafPair a)))
    (ha : a.first ≠ a.other) (fy : Absent y 2 (leafPair a)) :
    2 * (high s y a.first).card = s.card := by
  have m : [a.first,a.other] ∈ leafPair a :=
    (mem_orders _).mpr ⟨.refl _,fun _ h => False.elim (List.not_mem_nil h)⟩
  have eq : leafPair a = addKey a.first (orders [a.other] []) := by
    rw [leafPair,orders_free (by simp [ha]) (by simp [Untouched])]
  let x := v.transport (congrArg (addKey y) eq)
  have eb : Absent a.first 1 (orders [a.other] []) := orders_avoid _ (by simp [ha]) rfl
  have fa : Absent y 1 (singletonKey a.first) := by
    intro w hw
    rw [mem_singleton.mp hw]
    exact ⟨fun i hi => (fy _ m).1 i (by simp at hi; simp [hi]),rfl⟩
  have fb : Absent y 1 (orders [a.other] []) := by
    apply orders_avoid _ _ rfl
    intro hy
    have e : y = a.other := by simpa using hy
    have n := (fy _ m).1 a.other (by simp)
    simp [key,e] at n
  exact (x.focus (singleton_family a.first) eb fa fb).chance fa (View.top_one _)

end
end HeapBounds.HeldVisit.Posterior.Six
#print axioms HeapBounds.HeldVisit.Posterior.Six.free_orders
#print axioms HeapBounds.HeldVisit.Posterior.Six.leaf_half
