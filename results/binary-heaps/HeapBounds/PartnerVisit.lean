import HeapBounds.GuardedVisit

/-!
# The partner branch of the held insertion

On this branch the partner root dominates the held group. After a
possible internal comparison the two groups of fourteen may exchange
roles. The proof keeps this permutation explicit at the continuation.
-/
namespace HeapBounds.HeldVisit
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild
noncomputable section

variable {v : Val} {S : Word} {P : Tree → Prop}
    {a b : Heap} {d x y : ℕ} {m : Mark} {k : Heap → Prog}

theorem Plain.directed (ua : Plain v d a) (ub : Plain v d b) (ax : v a.root ≤ v x)
    (ba : v b.root ≤ v a.root) : Plain v (d+1) (.node x .D a b) :=
  .node ua ub ax (ba.trans ax) (.inr rfl) (fun _ => ba)

theorem Plain.unknown (ua : Plain v d a) (ub : Plain v d b) (ax : v a.root ≤ v x)
    (bx : v b.root ≤ v x) : Plain v (d+1) (.node x .U a b) :=
  .node ua ub ax bx (.inl rfl) (by simp)

theorem Plain.flagged {known : Bool} (ua : Plain v d a) (ub : Plain v d b)
    (ax : v a.root ≤ v x) (bx : v b.root ≤ v x) (dir : known → v b.root ≤ v a.root) :
    Plain v (d+1) (.node x (if known then .D else .U) a b) := by
  cases known
  · exact ua.unknown ub ax bx
  · exact ua.directed ub ax (dir rfl)

theorem partner_insert_valid {w t : Block} {delay : Bool} (side : Plain v 3 a)
    (win : Plain v 2 (.seven w)) (other : Plain v 2 (.seven t))
    (aw : v w.root ≤ v a.root) (wt : v t.root ≤ v w.root)
    (ia : a.keys ⊆ S) (iw : w.keys ⊆ S) (it : t.keys ⊆ S)
    (ix : x ∈ S) (iy : y ∈ S)
    (f : Finish v S P 4 (y :: (a.keys ++ (x :: (w.keys ++ t.keys)))) k) :
    Check v S P (partnerInsert x y delay a w t k) := by
  unfold partnerInsert
  apply ordinary_valid win iw ix
  intro ret z u
  cases ret with
  | high =>
    obtain ⟨p,l,eq,wx⟩ := u.high
    have plain : Plain v 3 (.node x .D z (.seven t)) :=
      l.directed other (by rw [eq]; exact wx) (by rw [eq]; exact wt)
    have perm : (Heap.node x .D z (.seven t)).keys.Perm (x :: (w.keys ++ t.keys)) := by
      rw [Heap.keys_node]
      exact (p.append_right _).cons _
    have inside : (Heap.node x .D z (.seven t)).keys ⊆ S := by
      intro j hj
      rcases List.mem_cons.mp (perm.mem_iff.mp hj) with rfl|h
      · exact ix
      exact (List.mem_append.mp h).elim (fun g => iw g) (fun g => it g)
    apply check_gt ix (ia a.mem)
    · intro gt
      have guard : crown v (.node x .D z (.seven t)) ≤ v a.root :=
        max_le (by rw [eq]; exact aw) (wt.trans aw)
      apply guard_valid true plain side.valid gt.le guard inside (ia a.mem) iy
      exact f.reorder (List.perm_append_comm.trans (perm.append_left a.keys) |>.cons y)
    · intro le
      apply directed_valid side plain.valid le ia iy
      exact f.reorder ((perm.append_left a.keys).cons y)
  | low =>
    obtain ⟨p,l,top⟩ := u.low
    have valid : Valid v 3 (.node w.root .U z (.seven t)) :=
      .node l other.valid top wt trivial
    apply directed_valid side valid aw ia iy
    apply f.reorder
    rw [Heap.keys_node]
    exact ((((p.append_right _).cons _).trans (List.Perm.swap _ _ _)).append_left a.keys).cons _
  | issue => exact False.elim (by have := u.issue.2.2.1; omega)

theorem apply_triple {h : Log} {t : Triple} (ok : ∀ e ∈ h, Answers v e)
    (cert : TEdges h t) : Plain v 1 (.triple t) :=
  Plain.flagged (.tip _) (.tip _) (Adaptive.Above.le cert.l ok) (Adaptive.Above.le cert.r ok)
    (fun e => Adaptive.Above.le (cert.dir e) ok)

theorem apply_block {h : Log} {t : Block} (ok : ∀ e ∈ h, Answers v e)
    (cert : BEdges h t) : Plain v 2 (.seven t) :=
  Plain.flagged (apply_triple ok cert.l) (apply_triple ok cert.r)
    (Adaptive.Above.le cert.fl ok) (Adaptive.Above.le cert.fr ok)
    (fun e => Adaptive.Above.le (cert.dir e) ok)

theorem apply_ready {h : Log} {t : Ready} (ok : ∀ e ∈ h, Answers v e)
    (cert : REdges h t) : Plain v 3 (.ready t) :=
  Plain.flagged (apply_block ok cert.l) (apply_block ok cert.r)
    (Adaptive.Above.le cert.fl ok) (Adaptive.Above.le cert.fr ok)
    (fun e => Adaptive.Above.le (cert.dir e) ok)

/-- Data needed at the first comparison, independent of how the pair of
physical groups was chosen. -/
structure Data (v : Val) (S : Word) (z : Staged) : Prop where
  x : z.x ∈ S
  y : z.y ∈ S
  iw : z.held.win.keys ⊆ S
  it : z.held.alt.keys ⊆ S
  ir : z.ready.keys ⊆ S
  win : Plain v 2 (.seven z.held.win)
  alt : Plain v 2 (.seven z.held.alt)
  larger : v z.held.alt.root ≤ v z.held.win.root
  ready : Plain v 3 (.ready z.ready)
  first : Plain v 2 (.seven z.ready.first)
  second : Plain v 2 (.seven z.ready.other)
  left : v z.ready.first.root ≤ v z.ready.root
  right : v z.ready.other.root ≤ v z.ready.root
  dir : z.ready.known → v z.ready.other.root ≤ v z.ready.first.root

theorem from_prepared {z : Staged} {h : Log} (u : Prepared z h)
    (ok : ∀ e ∈ h, Answers v e) : Data v (List.range 31) z := by
  have incl : z.labels ⊆ List.range 31 := fun _ m => u.labels.mem_iff.mp m
  have f : z.held.keys ++ z.ready.keys ⊆ List.range 31 :=
    fun _ m => incl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
  obtain ⟨l,a,r,b,part⟩ := u.held
  have oa : ∀ e ∈ l, Answers v e := fun e he => ok _ ((part e).mpr (.inl he))
  have ob : ∀ e ∈ r, Answers v e := fun e he => ok _ ((part e).mpr (.inr he))
  exact ⟨incl (List.mem_cons_of_mem _ List.mem_cons_self),incl List.mem_cons_self,
    fun _ m => f (List.mem_append_left _ (List.mem_append_left _ m)),
    fun _ m => f (List.mem_append_left _ (List.mem_append_right _ m)),
    fun _ m => f (List.mem_append_right _ m),
    apply_block oa a.first,apply_block oa a.second,Adaptive.Above.le a.larger oa,
    apply_ready ob b.edges,apply_block ob b.edges.l,apply_block ob b.edges.r,
    Adaptive.Above.le b.edges.fl ob,Adaptive.Above.le b.edges.fr ob,
    fun h => Adaptive.Above.le (b.edges.dir h) ob⟩

variable {z : Staged}

theorem exchange (u x : ℕ) (l r : Word) :
    ((u :: l) ++ (x :: r)).Perm (x :: (l ++ (u :: r))) := by
  apply List.perm_middle.trans
  exact List.perm_middle.symm.cons _

theorem exposed_valid (D : Data v S z)
    (win : v z.held.win.root ≤ v z.ready.root)
    (f : Finish v S P 4 z.labels k)
    (w u : Block) (pw : Plain v 2 (.seven w)) (pu : Plain v 2 (.seven u))
    (lead : v u.root ≤ v w.root) (bound : v w.root ≤ v z.ready.root)
    (perm : (w.keys ++ u.keys).Perm (z.ready.first.keys ++ z.ready.other.keys)) :
    Check v S P (if kind w = 2 then
      partnerInsert z.x z.y true (.node z.ready.root .D (.seven w) (.seven u))
        z.held.win z.held.alt k
      else partnerInsert z.x z.y (decide (kind w = 3))
        (.node z.ready.root .D (.seven z.held.win) (.seven z.held.alt)) w u k) := by
  have incl : (w.keys ++ u.keys) ⊆ S := fun _ he =>
    D.ir (List.mem_cons_of_mem _ (perm.mem_iff.mp he))
  split
  · have same : (Heap.node z.ready.root .D (.seven w) (.seven u)).keys.Perm z.ready.keys :=
      perm.cons _
    apply partner_insert_valid (pw.directed pu bound lead) D.win D.alt win D.larger
      (fun _ he => D.ir (same.mem_iff.mp he)) D.iw D.it D.x D.y
    exact f.reorder ((List.perm_append_comm.trans
      (same.append_left (z.x :: z.held.keys))).cons _)
  · have side : (Heap.node z.ready.root .D (.seven z.held.win) (.seven z.held.alt)).keys ⊆ S := by
      intro i hi
      change i ∈ z.ready.root :: (z.held.win.keys ++ z.held.alt.keys) at hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact D.ir List.mem_cons_self
      exact (List.mem_append.mp h).elim (fun h => D.iw h) (fun h => D.it h)
    apply partner_insert_valid (D.win.directed D.alt win D.larger) pw pu bound lead
      side (fun _ h => incl (List.mem_append_left _ h))
      (fun _ h => incl (List.mem_append_right _ h)) D.x D.y
    exact f.reorder (((exchange z.ready.root z.x z.held.keys (w.keys ++ u.keys)).trans
      (((perm.cons _).append_left z.held.keys).cons _)).cons _)

theorem partner_valid (D : Data v S z) (win : v z.held.win.root ≤ v z.ready.root)
    (f : Finish v S P 4 z.labels k) : Check v S P (partner z k) := by
  unfold partner
  dsimp only
  split
  · apply partner_insert_valid D.ready D.win D.alt win D.larger D.ir D.iw D.it D.x D.y
    exact f.reorder (List.perm_append_comm.cons _)
  · unfold exposeReady
    split
    · exact exposed_valid D win f _ _ D.first D.second (D.dir ‹_›) D.left .rfl
    · have a : z.ready.first.root ∈ S :=
        D.ir (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self))
      have b : z.ready.other.root ∈ S :=
        D.ir (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      exact check_gt a b
        (fun h => exposed_valid D win f _ _ D.first D.second h.le D.left .rfl)
        (fun h => exposed_valid D win f _ _ D.second D.first h D.right List.perm_append_comm)

end
end HeapBounds.HeldVisit
#print axioms HeapBounds.HeldVisit.partner_valid
