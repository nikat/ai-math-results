import HeapBounds.GuardReduction

/-!
# Conditioning a uniform view by the heap inequalities

The predicates here are local to a specific list of labels. Predicate
equivalence, even after permuting the labels, lets the proof rearrange
a conditional sample into a product of two independent order families.
This works with arbitrary further observations on either factor.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section

abbrev Condition := Val → Prop

def LocalTo (l : Word) (P : Condition) :=
  ∀ ⦃u v : Val⦄, (∀ i ∈ l, ∀ j ∈ l, u i > u j ↔ v i > v j) → (P u ↔ P v)

def place (w : Word) : Val := fun i => w.length - w.idxOf i

def familyOf (l : Word) (P : Condition) :=
  l.permutations.toFinset.filter fun w => P (place w)

structure Draw (s : Sample) (l : Word) (P : Condition) : Prop where
  unique : l.Nodup
  localTest : LocalTo l P
  law : Nonempty (View s (familyOf l P))

namespace Draw
variable {l r w : Word} {P Q : Condition} {s : Sample} {x y : ℕ}

theorem sorted_place (n : w.Nodup) : Sorted (place w) w := by
  rw [Sorted,List.pairwise_iff_getElem]
  intro i j hi hj lt
  simp only [place,n.idxOf_getElem _ hi,n.idxOf_getElem _ hj]
  omega

theorem order {v : Val} (hw : Sorted v w) {i j : ℕ} (a : i ∈ w) (b : j ∈ w) :
    v i > v j ↔ w.idxOf i < w.idxOf j := by
  have left := List.idxOf_lt_length_iff.mpr a
  have right := List.idxOf_lt_length_iff.mpr b
  have u := List.getElem_idxOf left
  have t := List.getElem_idxOf right
  rw [Sorted,List.pairwise_iff_getElem] at hw
  constructor
  · intro gt
    rcases lt_trichotomy (w.idxOf i) (w.idxOf j) with h|h|h
    · exact h
    · have eq : i = j := by grind
      rw [eq] at gt
      exact False.elim (lt_irrefl _ gt)
    · have f := hw _ _ right left h
      rw [u,t] at f
      exact False.elim (lt_asymm gt f)
  · intro h
    simpa only [u,t] using hw _ _ left right h

theorem same {u v : Val} (p : w.Perm l) (a : Sorted u w) (b : Sorted v w)
    (test : LocalTo l P) : P u ↔ P v :=
  test fun _ i _ j =>
    (order a (p.mem_iff.mpr i) (p.mem_iff.mpr j)).trans
      (order b (p.mem_iff.mpr i) (p.mem_iff.mpr j)).symm

theorem mem : w ∈ familyOf l P ↔ w.Perm l ∧ P (place w) := by
  simp [familyOf,List.mem_permutations]

theorem ok {v : Val} (t : LocalTo l P) (a : Sorted v w) :
    w ∈ familyOf l P ↔ w.Perm l ∧ P v := by
  have nd : w.Nodup := a.imp (fun {_ _} g e => by subst_vars; exact lt_irrefl _ g)
  rw [mem]
  exact and_congr_right fun p => same p (sorted_place nd) a t

theorem holds (d : Draw s l P) {σ : Ranks 31} (hs : σ ∈ s) : P (value σ) := by
  obtain ⟨v⟩ := d.law
  exact ((ok d.localTest (v.sorted _ hs)).mp (v.mem _ hs)).2

theorem distinct (d : Draw s l P) {σ : Ranks 31} (hs : σ ∈ s)
    (a : x ∈ l) (b : y ∈ l) (ne : x ≠ y) : value σ x ≠ value σ y := by
  obtain ⟨v⟩ := d.law
  have m := (mem.mp (v.mem _ hs)).1
  have i := m.mem_iff.mpr a
  have j := m.mem_iff.mpr b
  intro eq
  let w := v.read σ
  have e : w.idxOf x = w.idxOf y := by
    apply le_antisymm
    · exact le_of_not_gt (fun h => ne_of_gt ((order (v.sorted _ hs) j i).mpr h) eq.symm)
    · exact le_of_not_gt (fun h => ne_of_gt ((order (v.sorted _ hs) i j).mpr h) eq)
  have t := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr i)
  have u := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr j)
  exact ne (by unfold w at e; grind)

theorem convert (d : Draw s l P) (p : l.Perm r) (eq : ∀ v, P v ↔ Q v) :
    Draw s r Q := by
  refine ⟨p.nodup d.unique,?_,?_⟩
  · intro u v t
    rw [← eq,← eq]
    exact d.localTest fun i a j b => t i (p.mem_iff.mp a) j (p.mem_iff.mp b)
  · have e : familyOf l P = familyOf r Q := by
      ext w
      rw [mem,mem,eq]
      exact and_congr_left fun _ => ⟨fun h => h.trans p,fun h => h.trans p.symm⟩
    rw [← e]
    exact d.law

theorem test (d : Draw s l P) (t : LocalTo l Q) [DecidablePred fun σ : Ranks 31 => Q (value σ)] :
    Draw (s.filter fun σ => Q (value σ)) l (fun v => P v ∧ Q v) := by
  refine ⟨d.unique,fun _ _ e => and_congr (d.localTest e) (t e),?_⟩
  obtain ⟨a⟩ := d.law
  have eq : familyOf l (fun v => P v ∧ Q v) =
      (familyOf l P).filter fun w => Q (place w) := by
    ext w
    rw [mem,mem_filter,mem,and_assoc]
  rw [eq]
  refine ⟨a.take _ _ ?_⟩
  intro σ
  rw [mem_filter]
  apply and_congr_right
  intro hs
  have p := (mem.mp (a.mem _ hs)).1
  exact same p (a.sorted _ hs) (sorted_place (p.symm.nodup d.unique)) t

theorem win (d : Draw s l P) (a : x ∈ l) (b : y ∈ l) :
    Draw (high s x y) l (fun v => P v ∧ v x > v y) :=
  d.test (Q := fun v => v x > v y) fun _ _ e => e x a y b

theorem lose (d : Draw s l P) (a : x ∈ l) (b : y ∈ l) :
    Draw (low s x y) l (fun v => P v ∧ ¬v x > v y) :=
  d.test (Q := fun v => ¬v x > v y) fun _ _ e => not_congr (e x a y b)

theorem shape {b : Bool} {t : Side} (a : Shuffle.Pure t b l) :
    Family t b l.length (familyOf l P) := by
  intro w hw
  have p := (mem.mp hw).1
  exact ⟨fun _ hi => a _ (p.mem_iff.mp hi),p.length_eq⟩

theorem disjoint (n : (l ++ r).Nodup) : List.Disjoint l r :=
  fun _ i j => (List.nodup_append.mp n).2.2 _ i _ j rfl

theorem both (n : (l ++ r).Nodup) (a : LocalTo l P) (b : LocalTo r Q) :
    familyOf (l ++ r) (fun v => P v ∧ Q v) = pool (familyOf l P) (familyOf r Q) := by
  let t := tag l
  have ha := tag_on l
  have hb := tag_off (disjoint n)
  have e : left t (l ++ r) = l := by
    have f : r.filter t = [] := List.filter_eq_nil_iff.mpr fun _ h => by simp [t,hb _ h]
    simp only [left,List.filter_append,f,List.filter_eq_self.mpr ha,List.append_nil,t]
  have g : right t (l ++ r) = r := by
    have f : l.filter (opposite t) = [] :=
      List.filter_eq_nil_iff.mpr fun i hi => by simp [opposite,t,ha i hi]
    have j : r.filter (opposite t) = r :=
      List.filter_eq_self.mpr fun i hi => by simp [opposite,t,hb i hi]
    change (l ++ r).filter (opposite t) = r
    rw [List.filter_append,f,j,List.nil_append]
  ext w
  rw [mem,mem_pool (shape ha) (shape hb)]
  constructor
  · rintro ⟨p,y,z⟩
    have h := sorted_place (p.symm.nodup n)
    exact ⟨(ok a (h.filter t)).mpr ⟨e ▸ (show (left t w).Perm (left t (l ++ r)) from
        p.filter t),y⟩,
      (ok b (h.filter (opposite t))).mpr ⟨g ▸ (show (right t w).Perm (right t (l ++ r)) from
        p.filter (opposite t)),z⟩⟩
  · rintro ⟨i,j⟩
    have p := (List.filter_append_perm t w).symm.trans ((mem.mp i).1.append (mem.mp j).1)
    have h := sorted_place (p.symm.nodup n)
    exact ⟨p,((ok a (h.filter t)).mp i).2,((ok b (h.filter (opposite t))).mp j).2⟩

theorem proj (d : Draw s (l ++ r) (fun v => P v ∧ Q v)) (a : LocalTo l P) (b : LocalTo r Q) :
    Draw s l P ∧ Draw s r Q := by
  obtain ⟨v⟩ := d.law
  let u := v.transport (both d.unique a b)
  have n := List.nodup_append.mp d.unique
  exact ⟨⟨n.1,a,⟨u.projectLeft (shape (tag_on l)) (shape (tag_off (disjoint d.unique)))⟩⟩,
    ⟨n.2.1,b,⟨u.projectRight (shape (tag_on l)) (shape (tag_off (disjoint d.unique)))⟩⟩⟩

theorem one (x : ℕ) : familyOf [x] (fun _ => True) = singletonKey x := by
  ext w
  rw [mem,List.perm_singleton]
  simp [singletonKey]

theorem free (n : (x :: l).Nodup) (a : LocalTo l P) :
    familyOf (x :: l) P = addKey x (familyOf l P) := by
  have eq : P = (fun v => True ∧ P v) := by simp
  calc
    _ = familyOf ([x] ++ l) (fun v => True ∧ P v) := congrArg (familyOf _) eq
    _ = _ := by rw [both n (fun _ _ _ => Iff.rfl) a,one]; rfl

theorem discard (d : Draw s (x :: l) P) (a : LocalTo l P) : Draw s l P := by
  have e : Draw s ([x] ++ l) (fun v => True ∧ P v) := d.convert .rfl (by simp)
  exact (e.proj (fun _ _ _ => Iff.rfl) a).2

theorem front (n : (x :: l).Nodup) (h : ∀ v, P v → Higher v x l) : Top (familyOf (x :: l) P) x :=
  fun _ hw => (head_iff_higher (sorted_place ((mem.mp hw).1.symm.nodup n))
    (mem.mp hw).1).mpr (h _ (mem.mp hw).2)

theorem remove (d : Draw s (x :: l) (fun v => Higher v x l ∧ P v)) (a : LocalTo l P) :
    Draw s l P := by
  obtain ⟨u⟩ := d.law
  let T := familyOf (x :: l) (fun v => Higher v x l ∧ P v)
  have eq : residual T x = familyOf l P := by
    ext w
    rw [mem_residual,mem,mem]
    constructor
    · rintro ⟨p,_,m⟩
      have j := sorted_place (p.symm.nodup d.unique)
      exact ⟨p.cons_inv,(same p.cons_inv j.tail (sorted_place (List.nodup_cons.mp
        (p.symm.nodup d.unique)).2) a).mp m⟩
    · rintro ⟨p,m⟩
      have i := p.cons x
      have j := sorted_place (i.symm.nodup d.unique)
      exact ⟨i,(head_iff_higher j i).mp rfl,(same p (sorted_place
        (List.nodup_cons.mp (i.symm.nodup d.unique)).2) j.tail a).mp m⟩
  exact ⟨(List.nodup_cons.mp d.unique).2,a,⟨(u.remove (front d.unique (fun _ h => h.1))).transport eq⟩⟩

theorem below_of (d : Draw s l P) (a : x ∈ l) (b : y ∈ l) (ne : x ≠ y) :
    Draw (low s x y) l (fun v => P v ∧ v y > v x) := by
  have eq : low s x y = high s y x := by
    apply filter_congr
    intro σ h
    have t := d.distinct h a b ne
    omega
  rw [eq]
  exact d.win b a

theorem chance (d : Draw s (x :: y :: l) P) (a : LocalTo (y :: l) P)
    (h : ∀ v, P v → Higher v y l) :
    (l.length+2) * (high s x y).card = s.card := by
  obtain ⟨u⟩ := d.law
  have n := List.nodup_cons.mp d.unique
  have f : Absent x (l.length+1) (familyOf (y :: l) P) := by
    apply shape
    intro i hi
    have ne : i ≠ x := fun e => n.1 (e ▸ hi)
    simp [key,ne]
  exact (u.transport (free d.unique a)).chance f (front n.2 h)

theorem fair (d : Draw s ((x :: l) ++ (y :: r)) (fun v => P v ∧ Q v))
    (a : LocalTo (x :: l) P) (b : LocalTo (y :: r) Q)
    (h : ∀ v, P v → Higher v x l) (j : ∀ v, Q v → Higher v y r)
    (len : l.length = r.length) :
    2 * (high s x y).card = s.card := by
  obtain ⟨u⟩ := d.law
  let v := u.transport (both d.unique a b)
  have n := List.nodup_append.mp d.unique
  have left : Family (tag (x::l)) true (l.length+1) (familyOf (x::l) P) := shape (tag_on _)
  have right : Family (tag (x::l)) false (l.length+1) (familyOf (y::r) Q) := by
    rw [len]; exact shape (tag_off (disjoint d.unique))
  have i := front n.1 h
  have k := front n.2.1 j
  have eq : high s x y = s.filter fun σ => (v.read σ).head? = some x :=
    filter_congr fun _ hs => (View.top_iff (v.sorted _ hs) left right i k (v.mem _ hs)).symm
  rw [eq,v.count (fun w => w.head? = some x),v.size]
  have c := chosen_count left right i k
  rw [← two_mul] at c
  rw [mul_comm _ (l.length + 1),mul_assoc] at c
  rw [mul_comm _ (l.length+1)] at c
  rw [mul_left_comm 2]
  exact congrArg (Nat.mul v.number) (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos l.length) c)

theorem over (d : Draw s (x :: y :: l) P) (a : LocalTo (y :: l) P)
    (h : ∀ v, P v → Higher v y l) : Draw (high s x y) (y :: l) P := by
  apply remove (x:=x) _ a
  apply (d.win List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)).convert .rfl
  intro v
  exact ⟨fun m => ⟨fun i hi => (List.mem_cons.mp hi).elim (fun e => e ▸ m.2)
    (fun e => lt_trans (h _ m.1 _ e) m.2),m.1⟩,
    fun m => ⟨m.2,m.1 _ List.mem_cons_self⟩⟩

theorem under (d : Draw s (x :: y :: l) (fun v => Higher v y l ∧ P v))
    (a : LocalTo l P) : Draw (low s x y) (x :: l) P := by
  have ne : x ≠ y := fun e => (List.nodup_cons.mp d.unique).1 (e ▸ List.mem_cons_self)
  have ap : LocalTo (x :: l) P :=
    fun _ _ t => a fun i hi j hj => t _ (List.mem_cons_of_mem _ hi) _ (List.mem_cons_of_mem _ hj)
  apply remove (x := y) _ ap
  apply (d.below_of List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) ne).convert
    (.swap _ _ _)
  simp [Higher]
  tauto

end Draw

namespace LocalTo
variable {l r : Word} {P Q : Condition} {x : ℕ}

theorem sub (t : LocalTo l P) (p : l ⊆ r) : LocalTo r P :=
  fun _ _ e => t (fun _ a _ b => e _ (p a) _ (p b))

theorem free (t : LocalTo l P) (x : ℕ) : LocalTo (x :: l) P :=
  t.sub (fun _ i => List.mem_cons_of_mem _ i)

theorem both (a : LocalTo l P) (b : LocalTo r Q) :
    LocalTo (l ++ r) (fun v => P v ∧ Q v) :=
  fun _ _ e => and_congr (a.sub (List.subset_append_left _ _) e)
    (b.sub (List.subset_append_right _ _) e)

theorem top (t : LocalTo l P) (x : ℕ) :
    LocalTo (x :: l) (fun v => Higher v x l ∧ P v) := by
  intro _ _ e
  exact and_congr (forall_congr' fun _ => forall_congr' fun h =>
    e _ List.mem_cons_self _ (List.mem_cons_of_mem _ h)) (t.free x e)

end LocalTo
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Draw.proj
#print axioms HeapBounds.HeldVisit.Posterior.Draw.fair
#print axioms HeapBounds.HeldVisit.Posterior.Draw.under
