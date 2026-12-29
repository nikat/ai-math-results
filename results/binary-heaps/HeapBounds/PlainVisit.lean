import HeapBounds.Deferred

/-!
# The ordinary insertion with a deferred triple

The result describes both the labels and the heap order. On a high
return from a nonvacant root the old root stays in the block. On a
high return from a vacancy either the new key or the previous guard
can be placed above the resulting children.
-/
namespace HeapBounds.HeldVisit
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild
noncomputable section

def Check (v : Val) (S : Word) (P : Tree → Prop) (p : Prog) :=
  P (p.run v) ∧ p.Uses v S

variable {v : Val} {S : Word} {P : Tree → Prop}
    {a b : Heap} {d x y r : ℕ} {m : Mark} {vacant delay : Bool} {k : Sink}

theorem check_gt {q t : Prog} (i : x ∈ S) (j : y ∈ S)
    (gt : v x > v y → Check v S P q) (lo : v x ≤ v y → Check v S P t) :
    Check v S P (greater x y q t) := by
  by_cases win : v x > v y
  · have e : ¬v y ≥ v x := not_le_of_gt win
    rw [Check,greater_run,ite_eq_left win,greater,Prog.Uses,ite_eq_right e]
    exact ⟨(gt win).1,j,i,(gt win).2⟩
  · have e : v y ≥ v x := le_of_not_gt win
    rw [Check,greater_run,ite_eq_right win,greater,Prog.Uses,ite_eq_left e]
    exact ⟨(lo e).1,j,i,(lo e).2⟩

/-- The old root is kept on a high return unless it is a vacancy. -/
structure ChangeAt (v : Val) (d x : ℕ) (vacant : Bool) (t : Heap) (ret : Return)
    (z : Heap) : Prop where
  perm : z.keys.Perm (if ret = .high ∧ vacant = false then t.keys else x :: t.descKeys)
  info : match ret with
    | .low => Valid v d z ∧ v z.root ≤ v t.root ∧ (vacant → v z.root = crown v t)
    | .high => Plain v d z ∧ z.root = (if vacant then x else t.root) ∧
        (vacant = false → v t.root ≤ v x) ∧ (vacant → Valid v d (z.set t.root) ∧ crown v z = crown v t ∧ openDirected z)
    | .issue => Pending v t.root z ∧ d = 1 ∧ vacant = false

abbrev Accept (v : Val) (S : Word) (P : Tree → Prop) (d x : ℕ) (vacant : Bool)
    (a : Heap) (k : Sink) := ∀ ret z, ChangeAt v d x vacant a ret z → Check v S P (k ret z)

theorem ChangeAt.high {t z : Heap} (u : ChangeAt v d x false t .high z) :
    z.keys.Perm t.keys ∧ Plain v d z ∧ z.root = t.root ∧ v t.root ≤ v x :=
  ⟨u.perm,u.info.1,u.info.2.1,u.info.2.2.1 rfl⟩

theorem ChangeAt.low {t z : Heap} (u : ChangeAt v d x vacant t .low z) :
    z.keys.Perm (x :: t.descKeys) ∧ Valid v d z ∧ v z.root ≤ v t.root :=
  ⟨by simpa using u.perm,u.info.1,u.info.2.1⟩

theorem ChangeAt.issue {t z : Heap} (u : ChangeAt v d x vacant t .issue z) :
    z.keys.Perm (x :: t.descKeys) ∧ Pending v t.root z ∧ d = 1 ∧ vacant = false :=
  ⟨by simpa using u.perm,u.info⟩

theorem ascent_valid {t : Heap} (rx : x ∈ S) (rt : r ∈ S)
    (root : t.root = r) (winner : crown v t = v a.root) (l : Plain v d a) (u : Plain v d b) (lt : v a.root ≤ v r)
    (ub : v b.root ≤ v a.root) (beats : v a.root ≤ v x)
    (perm : (a.keys ++ b.keys).Perm t.descKeys)
    (cont : Accept v S P (d+1) x vacant t k) :
    Check v S P (ascent x r vacant .D a b k) := by
  subst r
  have keep : Plain v (d+1) (.node t.root .D a b) :=
    .node l u lt (ub.trans lt) (.inr rfl) (fun _ => ub)
  have put : Plain v (d+1) (.node x .D a b) :=
    .node l u beats (ub.trans beats) (.inr rfl) (fun _ => ub)
  cases vacant
  · rw [ascent,ite_eq_right (by decide : ¬false = true)]
    apply check_gt rx rt
    · intro win
      exact cont _ _ ⟨by rw [Heap.keys_node]; exact perm.cons _,
        keep,rfl,fun _ => win.le,by simp⟩
    · intro lose
      exact cont _ _ ⟨by rw [Heap.keys_node]; simpa using perm.cons x,put.valid,lose,by simp⟩
  · simp only [ascent,ite_true]
    exact cont _ _ ⟨by rw [Heap.keys_node]; simpa using perm.cons x,
      put,rfl,by simp,fun _ => ⟨keep.valid,(max_eq_left ub).trans winner.symm,rfl⟩⟩

theorem expose_valid {f : Heap → Heap → Prog}
    (l : a.root ∈ S) (u : b.root ∈ S) (known : m = .D → v b.root ≤ v a.root)
    (yes : v b.root ≤ v a.root → Check v S P (f a b))
    (no : v a.root ≤ v b.root → Check v S P (f b a)) :
    Check v S P (expose m a b f) := by
  unfold expose
  split
  · exact yes (known ‹_›)
  · exact check_gt l u (fun h => yes h.le) no

theorem follow_tip {t : Heap} {i j : ℕ}
    (rx : x ∈ S) (ri : i ∈ S) (rt : r ∈ S)
    (root : t.root = r) (winner : crown v t = v i) (lt : v i ≤ v r) (ji : v j ≤ v i)
    (perm : [i,j].Perm t.descKeys) (cont : Accept v S P 1 x vacant t k) :
    Check v S P (greater x i (ascent x r vacant .D (.tip i) (.tip j) k)
      (k .low (.node i .U (.tip x) (.tip j)))) := by
  apply check_gt rx ri
  · intro beats
    exact ascent_valid rx rt root winner (.tip _) (.tip _) lt ji beats.le perm cont
  · intro lost
    refine cont _ _ ⟨?_,.node (.tip _) (.tip _) lost ji trivial,?_,fun _ => winner.symm⟩
    · simp only [reduceCtorEq,false_and,ite_false]
      exact (List.Perm.swap _ _ _).trans (perm.cons x)
    · rw [root]; exact lt

theorem triple_valid {i j : ℕ}
    (rx : x ∈ S) (ri : i ∈ S) (rj : j ∈ S) (rt : r ∈ S)
    (lt : v i ≤ v r) (jt : v j ≤ v r) (known : m = .D → v j ≤ v i)
    (cont : Accept v S P 1 x vacant (.node r m (.tip i) (.tip j)) k) :
    Check v S P (atTriple x r m (.tip i) (.tip j) delay vacant k) := by
  unfold atTriple
  split
  · rename_i cond
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at cond
    obtain ⟨⟨_,rfl⟩,rfl⟩ := cond
    apply check_gt rx ri
    · intro win
      apply check_gt rx rt
      · intro up
        exact cont _ _ ⟨.rfl,.node (.tip _) (.tip _) lt jt (.inl rfl) (by simp),
          rfl,fun _ => up.le,by simp⟩
      · intro low
        refine cont _ _ ⟨?_,.mk win.le low jt,rfl,rfl⟩
        exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
    · intro lost
      refine cont _ _ ⟨?_,.mk lost lt jt,rfl,rfl⟩
      exact ((List.Perm.swap _ _ _).cons _).trans
        ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
  · apply expose_valid ri rj known
    · intro ij
      exact follow_tip (t := .node r m (.tip i) (.tip j)) rx ri rt rfl (max_eq_left ij) lt ij .rfl cont
    · intro ij
      exact follow_tip (t := .node r m (.tip i) (.tip j)) rx rj rt rfl (max_eq_right ij) jt ij (.swap _ _ _) cont

theorem follow_node {t : Heap}
    (rx : x ∈ S) (rt : r ∈ S)
    (root : t.root = r) (winner : crown v t = v a.root) (ub : Plain v (d+1) b) (lt : v a.root ≤ v r)
    (ji : v b.root ≤ v a.root)
    (perm : (a.keys ++ b.keys).Perm t.descKeys)
    (cont : Accept v S P (d+2) x vacant t k) :
    Accept v S P (d+1) x false a (fun result z =>
      match result with
      | .high => ascent x r vacant .D z b k
      | .low => k .low (.node a.root .U z b)
      | .issue => k .low (.node a.root .Q z b)) := by
  subst r
  intro ret z res
  cases ret with
  | high =>
    obtain ⟨s,l,e,f⟩ := res.high
    exact ascent_valid rx rt rfl (by rw [e]; exact winner) l ub (by rw [e]; exact lt)
      (by rw [e]; exact ji) (by rw [e]; exact f) ((s.append_right _).trans perm) cont
  | low =>
    obtain ⟨s,l,e⟩ := res.low
    refine cont _ _ ⟨?_,.node l ub.valid e ji trivial,lt,fun _ => winner.symm⟩
    rw [Heap.keys_node]
    simp only [reduceCtorEq,false_and,ite_false]
    exact ((s.append_right _).cons _).trans
      ((List.Perm.swap _ _ _).trans (perm.cons x))
  | issue =>
    obtain ⟨s,p,eq,_⟩ := res.issue
    have ed : d = 0 := by omega
    subst d
    refine cont _ _ ⟨?_,.due p ub.valid ji,lt,fun _ => winner.symm⟩
    rw [Heap.keys_node]
    simp only [reduceCtorEq,false_and,ite_false]
    exact ((s.append_right _).cons _).trans
      ((List.Perm.swap _ _ _).trans (perm.cons x))

theorem ordinary_valid (plain : Plain v (d+1) a) (inside : a.keys ⊆ S)
    (rx : x ∈ S) (cont : Accept v S P (d+1) x vacant a k) :
    Check v S P (ordinary x delay (d+1) vacant a k) := by
  induction d generalizing a vacant k with
  | zero =>
    cases plain with
    | @node a b r _ m l u lt jt _ known =>
      cases l with
      | tip i =>
        cases u with
        | tip j =>
          have ri := inside (Heap.sub_l r m (.tip i) (.tip j) (Heap.mem _))
          have rj := inside (Heap.sub_r r m (.tip i) (.tip j) (Heap.mem _))
          rw [ordinary]
          exact triple_valid rx ri rj (inside (Heap.mem _)) lt jt known cont
  | succ d ih =>
    cases plain with
    | @node a b r _ m l u lt jt _ known =>
      have i := (Heap.sub_l r m a b).trans inside
      have j := (Heap.sub_r r m a b).trans inside
      have rt := inside (Heap.mem _)
      rw [ordinary]
      apply expose_valid (i a.mem) (j b.mem) known
      · intro lead
        apply ih l i
        exact follow_node (t := .node r m a b) rx rt rfl (max_eq_left lead) u lt lead (by rw [Heap.descKeys_node]) cont
      · intro lead
        apply ih u j
        exact follow_node (t := .node r m a b) rx rt rfl (max_eq_right lead) l jt lead
          (by rw [Heap.descKeys_node]; exact List.perm_append_comm) cont

end
end HeapBounds.HeldVisit
#print axioms HeapBounds.HeldVisit.ordinary_valid
