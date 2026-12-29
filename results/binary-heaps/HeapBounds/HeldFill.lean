import HeapBounds.PartnerVisit

/-!
# Correctness of the held fill on original labels

The ordinary test order is convenient for proving the marked output
invariant. The pointwise comparison substitution then transfers both
the continuations and the set of permitted labels to the early order.
-/
namespace HeapBounds.HeldVisit
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild
noncomputable section

variable {v : Val} {S : Word} {P : Tree → Prop}
    {z : Staged} {t : Block} {h : Log} {k : Heap → Prog}

theorem attach_checked {A : Type} {q : Cmd A} {a : A} {f : A → Prog}
    (e : Executes q v h a) (inside : Inside S h) (tail : Check v S P (f a)) :
    Check v S P (q f) := by
  refine ⟨by rw [e.out]; exact tail.1,Adaptive.uses_of_trace ?_⟩
  rw [e.log]
  exact inside.join (labels_used tail.2)

theorem follows {A : Type} {q : Cmd A} {a : A} (e : Executes q v h a) :
    ∀ b ∈ h, Answers v b := by
  have prefixT : h <+: trace (q (fun _ => .pure .nil)) v :=
    by rw [e.log]; exact List.prefix_append _ _
  exact (replay prefixT v).mp prefixT

structure Aligned (v : Val) (z : Staged) (t : Block) : Prop where
  perm : t.keys.Perm (z.x :: below7 z.held.win)
  valid : Plain v 2 (.seven t)
  low : t.known = false → v t.root ≤ v z.held.win.root
  high : t.known → t.root = z.x ∧ Plain v 2 (.seven {t with root := z.held.win.root})

theorem aligned {g : Log} (u : Prepared z g) (ok : ∀ e ∈ g, Answers v e) :
    ∃ t l, Executes z.insert v l t ∧ Inside z.labels l ∧ Aligned v z t := by
  let w := {z.held.win with known := false}
  obtain ⟨b,l,e,c⟩ := align7_edges v z.x w
  have sub : withinSide (tag z.held.keys) g ⊆ g ++ l :=
    fun _ he => List.mem_append_left _ (List.mem_filter.mp he).1
  have orig := u.held_part.first.sub sub
  have clean : BEdges (g++l) w := ⟨orig.l,orig.r,orig.fl,orig.fr,by simp [w]⟩
  have all : ∀ e ∈ g ++ l, Answers v e := by
    intro b hb
    exact (List.mem_append.mp hb).elim (ok b) (follows e b)
  obtain ⟨t,lo,up⟩ := c.cert _ (List.subset_append_right _ _) clean
  refine ⟨b,l,e,c.uses.sub ?_,c.perm,apply_block all t,
    fun s => Adaptive.Above.le (lo s) all,fun s => ⟨c.high s,apply_block all (up s)⟩⟩
  intro i hi
  apply List.mem_cons_of_mem
  rcases List.mem_cons.mp hi with rfl|hi
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_cons_of_mem _ hi)))

/-- The high child may exchange orientation with the sibling without
changing the multiset of labels. -/
def upperKeys (z : Staged) := z.x :: z.held.keys

theorem Aligned.side (a : Aligned v z t) (m : Mark) :
    (Heap.node z.held.win.root m (.seven t) (.seven z.held.alt)).keys.Perm (upperKeys z) :=
  ((a.perm.append_right z.held.alt.keys).cons z.held.win.root).trans (List.Perm.swap _ _ _)

theorem Aligned.swap (a : Aligned v z t) :
    (Heap.node z.held.win.root .D (.seven z.held.alt) (.seven t)).keys.Perm (upperKeys z) :=
  (List.perm_append_comm.cons _).trans (a.side .D)

theorem Aligned.guard (a : Aligned v z t) (up : t.known) :
    (Heap.node z.x .D ((Heap.seven t).set z.held.win.root) (.seven z.held.alt)).keys.Perm
      (upperKeys z) := by
  have p := a.perm
  rw [Block.keys,(a.high up).1] at p
  exact (((List.Perm.cons_inv p).cons z.held.win.root).append_right z.held.alt.keys).cons z.x

theorem side_finish (a : Heap) (D : Data v S z)
    (above : v z.ready.root ≤ v z.held.win.root)
    (valid : Plain v 3 a) (root : a.root = z.held.win.root)
    (perm : a.keys.Perm (upperKeys z))
    (f : Finish v S P 4 z.labels k) : Check v S P (directed z.y a (.ready z.ready) k) := by
  have inside : a.keys ⊆ S := by
    intro i hi
    rcases List.mem_cons.mp (perm.mem_iff.mp hi) with rfl|h
    · exact D.x
    · exact (List.mem_append.mp h).elim (fun g => D.iw g) (fun g => D.it g)
  exact directed_valid valid D.ready.valid (by rw [root]; exact above) inside D.y
    (f.reorder ((perm.append_right z.ready.keys).cons z.y))

theorem regular_valid (D : Data v S z) (A : Aligned v z t)
    (above : v z.ready.root ≤ v z.held.win.root) (f : Finish v S P 4 z.labels k) :
    Check v S P (regular z.x z.held.win.root z.held.alt.root (attach z k) t) := by
  unfold regular
  split
  · rename_i up
    obtain ⟨xt,put⟩ := A.high up
    apply check_gt D.x (D.iw List.mem_cons_self)
    · intro win
      let a := Heap.node z.x .D ((Heap.seven t).set z.held.win.root) (.seven z.held.alt)
      have valid : Plain v 3 a := put.directed D.alt win.le D.larger
      have inside : a.keys ⊆ S := by
        intro i hi
        rcases List.mem_cons.mp ((A.guard up).mem_iff.mp hi) with rfl|h
        · exact D.x
        · exact (List.mem_append.mp h).elim (fun g => D.iw g) (fun g => D.it g)
      have guard : v z.ready.root ≤ crown v a := le_trans above (le_max_left _ _)
      exact guard_valid false valid D.ready.valid (above.trans win.le) guard inside
        (D.ir List.mem_cons_self) D.y (f.reorder (((A.guard up).append_right z.ready.keys).cons _))
    · intro lose
      apply check_gt D.x (D.it List.mem_cons_self)
      · intro dir
        have main : v (Heap.seven t).root ≤ v z.held.win.root :=
          by change v t.root ≤ _; rw [xt]; exact lose
        have lead : v (Heap.seven z.held.alt).root ≤ v (Heap.seven t).root :=
          by change v z.held.alt.root ≤ v t.root; rw [xt]; exact dir.le
        exact side_finish _ D above (A.valid.directed D.alt main lead) rfl (A.side .D) f
      · intro back
        have lead : v (Heap.seven t).root ≤ v (Heap.seven z.held.alt).root :=
          by change v t.root ≤ _; rw [xt]; exact back
        exact side_finish _ D above (D.alt.directed A.valid D.larger lead) rfl A.swap f
  · rename_i low
    exact side_finish _ D above
      (A.valid.unknown D.alt (A.low (Bool.eq_false_iff.mpr low)) D.larger)
      rfl (A.side .U) f

theorem ordinary_check (u : Prepared z h) (ok : ∀ e ∈ h, Answers v e)
    (f : Finish v (List.range 31) P 4 z.labels k) :
    Check v (List.range 31) P (ordinaryOrder z k) := by
  have D := from_prepared u ok
  unfold ordinaryOrder Staged.ordinary
  apply check_gt (D.ir List.mem_cons_self) (D.iw List.mem_cons_self)
  · intro ge
    exact partner_valid D ge.le f
  · intro above
    obtain ⟨t,l,e,uses,a⟩ := aligned u ok
    exact attach_checked e (uses.sub (fun _ hi => u.labels.mem_iff.mp hi))
      (regular_valid D a above f)

theorem early_check {σ : Ranks 31} {p : Prog} (u : Prepared z h)
    (seen : Seen 31 p h) (hs : σ ∈ paths 31 p h)
    (f : Finish (value σ) (List.range 31) P 4 z.labels k) :
    Check (value σ) (List.range 31) P (earlyOrder z k) := by
  have pre := (mem_paths σ).mp hs
  have ok := (replay pre (value σ)).mp pre
  have regular := ordinary_check u ok f
  have c := pointwise (u.frame seen) (u.groups seen) (attach z k) hs
  have out : (ordinaryOrder z k).run (value σ) = (earlyOrder z k).run (value σ) := c.output
  exact ⟨out ▸ regular.1,c.uses.mp regular.2⟩

/-- The marked thirty-one may be passed directly to a subsequent
program. The continuation only needs to handle valid marked heaps
whose labels are a permutation of the initial 31 positions. -/
theorem program_valid {i : Inventory31} (lab : i.labels.Perm (List.range 31))
    (σ : Ranks 31) (f : Finish (value σ) (List.range 31) P 4 (List.range 31) k) :
    Check (value σ) (List.range 31) P (HeldVisit.program i k) := by
  obtain ⟨z,h,e,u,_⟩ := staged_build i (value σ) lab
  have seen := reach e u (fun t => earlyOrder t k)
  have hs : σ ∈ paths 31 (HeldVisit.program i k) h := by
    rw [mem_paths,program,e.log]
    exact List.prefix_append _ _
  have inside : Inside (List.range 31) h := by
    apply u.inside.sub
    exact fun _ hi => u.labels.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
  exact attach_checked (f := fun t => earlyOrder t k) e inside (early_check u seen hs (f.reorder u.labels))

def shape31 : Tree := .node 0
  (.node 1 (OrdinaryFifteen.shape7 2) (OrdinaryFifteen.shape7 9)) (.node 16 (OrdinaryFifteen.shape7 17) (OrdinaryFifteen.shape7 24))

theorem shape31_keys : shape31.keys = List.range 31 := rfl

theorem shape31_perfect : Perfect 5 shape31 := by
  have seven (r : ℕ) : Perfect 3 (OrdinaryFifteen.shape7 r) :=
    .step (.step (.step .zero .zero) (.step .zero .zero))
      (.step (.step .zero .zero) (.step .zero .zero))
  exact .step (.step (seven _) (seven _)) (.step (seven _) (seven _))

theorem same_shape {n : ℕ} {a b : Tree} (s : Perfect n a) (t : Perfect n b) :
    a.shape = b.shape := by
  induction s generalizing b with
  | zero => cases t; rfl
  | step l r i j =>
    cases t with
    | step a b => rw [Tree.shape,Tree.shape,i a,j b]

/-- Obtain an ordinary heap by resolving precisely the outstanding
deferred triples. This finalization is only needed at a stopping cut. -/
def complete (i : Inventory31) := HeldVisit.program i repair

theorem good {i : Inventory31} (lab : i.labels.Perm (List.range 31)) :
    Good 31 shape31 (complete i) := by
  intro σ
  rw [shape31_keys]
  let post := fun t : Tree =>
    t.shape = shape31.shape ∧ t.keys.Perm (List.range 31) ∧ t.Heap (value σ)
  have f : Finish (value σ) (List.range 31) post 4 (List.range 31) repair := by
    intro a valid perm
    have c := settlement valid
    exact ⟨⟨same_shape c.shape shape31_perfect,c.keys.trans perm,c.good⟩,
      Prog.uses_mono _ _ _ _ c.uses (fun _ hi => perm.mem_iff.mp hi)⟩
  obtain ⟨⟨shape,keys,heap⟩,uses⟩ := program_valid lab σ f
  exact ⟨shape,keys,heap,uses⟩

theorem admissible {i : Inventory31} (lab : i.labels.Perm (List.range 31)) :
    AdmissibleAt 31 (complete i) := by
  have perfect {n : ℕ} {t : Tree} (u : Perfect n t) : Complete n t := by
    induction u with
    | zero => exact .zero
    | step _ r l _ => exact .left l r
  have fit : Fits 31 shape31 := by
    rw [Fits,shape31_keys]
    exact ⟨List.nodup_range,fun _ hi => List.mem_range.mp hi⟩
  exact ⟨5,shape31,perfect shape31_perfect,fit,rfl,good lab⟩

end
end HeapBounds.HeldVisit

#print axioms HeapBounds.HeldVisit.program_valid
#print axioms HeapBounds.HeldVisit.good
#print axioms HeapBounds.HeldVisit.admissible
