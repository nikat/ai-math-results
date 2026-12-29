import HeapBounds.HeldFill

/-!
# Marked outputs and charges on the same path

We keep the exact comparison list up to the point where the marked
thirty-one is handed to its continuation. The list and the state are
independent of the choice of continuation. The bounds below are for
the two free keys, after the preceding builds and selection.
-/
namespace HeapBounds.HeldVisit
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.OrdinaryFifteen
noncomputable section

abbrev Emits (v : Val) (n : ℕ) (q : Cmd Heap) :=
  ∃ a l, Executes q v l a ∧ l.length ≤ n

namespace Emits

variable {n m : ℕ} {v : Val} {q t : Cmd Heap}

theorem mono (e : Emits v n q) (h : n ≤ m) : Emits v m q := by
  obtain ⟨a,l,f,g⟩ := e
  exact ⟨a,l,f,g.trans h⟩

theorem pure (a : Heap) : Emits v n (fun k => k a) := ⟨a,[],Executes.ret _ _,Nat.zero_le _⟩

theorem gt {i j : ℕ} (e : Emits v n q) (f : Emits v n t) :
    Emits v (n+1) (fun k => greater i j (q k) (t k)) := by
  by_cases yes : v i > v j
  · obtain ⟨a,l,g,r⟩ := e
    exact ⟨a,_,g.gt yes _,Nat.succ_le_succ r⟩
  · obtain ⟨a,l,g,r⟩ := f
    exact ⟨a,_,g.le yes _,Nat.succ_le_succ r⟩

theorem observed {a b : Heap} {mark : Mark} {k : Heap → Heap → Cmd Heap}
    (e : ∀ i j, Emits v n (k i j)) :
    Emits v (n+1) (fun f => expose mark a b (fun i j => k i j f)) := by
  by_cases directed : mark = .D
  · simp only [expose,directed,ite_true]
    exact (e _ _).mono (Nat.le_succ _)
  · simp only [expose,ite_eq_right directed]
    exact gt (e a b) (e b a)

theorem ascend {a b : Heap} {mark : Mark} {x r : ℕ} {vacant : Bool}
    {k : Return → Heap → Cmd Heap} (e : ∀ i j, Emits v n (k i j)) :
    Emits v (n + (if vacant then 0 else 1))
      (fun f => ascent x r vacant mark a b (fun i j => k i j f)) := by
  cases vacant
  · exact gt (e _ _) (e _ _)
  · exact e _ _

theorem last {a b : Heap} {mark : Mark} {x r : ℕ} {vacant delay : Bool}
    {k : Return → Heap → Cmd Heap} (e : ∀ i j, Emits v n (k i j)) :
    Emits v (n + (if vacant then 0 else 1) + 2)
      (fun f => atTriple x r mark a b delay vacant (fun i j => k i j f)) := by
  let m := n + (if vacant then 0 else 1)
  have extra (i j) : Emits v m (k i j) := (e i j).mono (Nat.le_add_right _ _)
  by_cases deferred : (delay && !vacant && decide (mark = .U)) = true
  · simp only [atTriple,deferred,ite_true]
    exact gt (gt (extra _ _) (extra _ _)) ((extra _ _).mono (Nat.le_succ _))
  · simp only [atTriple,ite_eq_right deferred]
    apply observed
    intro w u
    exact gt (ascend e) (extra _ _)

theorem visit {a : Heap} {x : ℕ} {vacant delay : Bool} {d : ℕ}
    {k : Return → Heap → Cmd Heap} (e : ∀ i j, Emits v n (k i j)) :
    Emits v (n + (if vacant then 0 else 1) + 2*d)
      (fun f => ordinary x delay d vacant a (fun i j => k i j f)) := by
  induction d generalizing n a vacant k with
  | zero =>
    simp only [ordinary,mul_zero,add_zero]
    exact (e _ _).mono (Nat.le_add_right _ _)
  | succ d ih =>
    cases a with
    | tip r =>
      rw [show (fun f => ordinary x delay (d+1) vacant (.tip r) (fun i j => k i j f)) =
        k .low (.tip r) by funext f; simp [ordinary]]
      exact (e _ _).mono (by omega)
    | node r mark a b =>
      cases d with
      | zero =>
        simp only [ordinary]
        exact last e
      | succ d =>
        simp only [ordinary]
        let m := n + (if vacant then 0 else 1)
        rw [show n + (if vacant then 0 else 1) + 2*(d+1+1) = m + 1 + 2*(d+1) + 1 by
          unfold m; omega]
        apply observed
        intro w u
        let t : Return → Heap → Cmd Heap := fun i j f =>
          match i with
          | .high => ascent x r vacant .D j u (fun i j => k i j f)
          | .low => k .low (.node w.root .U j u) f
          | .issue => k .low (.node w.root .Q j u) f
        have aux (i j) : Emits v m (t i j) := by
          cases i with
          | high => exact ascend e
          | low | issue => exact (e _ _).mono (Nat.le_add_right _ _)
        exact ih (a := w) (vacant := false) aux

end Emits

namespace Emits
variable {v : Val} {a b : Heap} {x y : ℕ} {flag : Bool}

theorem guard : Emits v 8 (guardFill y flag a b) := by
  unfold guardFill
  apply visit (n := 2)
  intro r z
  by_cases high : r = .high
  · simp only [high,ite_true]
    cases flag
    · exact gt (pure _) (pure _)
    · exact gt (pure _) (gt (pure _) (pure _))
  · simp only [ite_eq_right high]
    cases flag <;> exact pure _

theorem direct : Emits v 7 (directed y a b) := by
  unfold directed
  apply visit (n := 0)
  intro r z
  cases r <;> exact pure _

theorem open_side {w t : Block} :
    Emits v 14 (partnerInsert x y flag a w t) := by
  unfold partnerInsert
  apply visit (n := 9)
  intro r z
  cases r with
  | high => exact gt guard (direct.mono (by decide))
  | low | issue => exact direct.mono (by decide)

theorem alternative (z : Staged) : Emits v 15 (partner z) := by
  unfold partner
  dsimp only
  by_cases skip : z.ready.code = 18
  · simp only [skip,ite_true]
    exact open_side.mono (by decide)
  · simp only [ite_eq_right skip]
    let cont : Block → Block → Cmd Heap := fun w u k =>
      if kind w = 2 then
        partnerInsert z.x z.y true (.node z.ready.root .D (.seven w) (.seven u))
          z.held.win z.held.alt k
      else
        partnerInsert z.x z.y (decide (kind w = 3))
          (.node z.ready.root .D (.seven z.held.win) (.seven z.held.alt)) w u k
    have bound (w u : Block) : Emits v 14 (cont w u) := by
      unfold cont
      by_cases h : kind w = 2
      · simp only [h,ite_true]
        exact open_side
      · simp only [ite_eq_right h]
        exact open_side
    by_cases known : z.ready.known
    · simp only [exposeReady,known,ite_true]
      exact (bound _ _).mono (by decide)
    · simp only [exposeReady,ite_eq_right known]
      exact gt (bound _ _) (bound _ _)

theorem early_resume (z : Staged) (t : Block) :
    Emits v 10 (fun k => early z.x z.held.win.root z.held.alt.root (attach z k) t) := by
  by_cases high : t.known
  · simp only [early,high,ite_true,attach]
    exact gt (gt guard (direct.mono (by decide))) (direct.mono (by decide))
  · simp only [early,ite_eq_right high,attach]
    exact direct.mono (by decide)

theorem plan7 {f : Block → Cmd Heap} {n : ℕ} (bound : ∀ t, Emits v n (f t))
    (i : ℕ) (a b : Triple) :
    Emits v (n+3) (fun k => down7 i a b (fun t => f t k)) := by
  have step (l r : ℕ) :
      Emits v (n+2) (fun k => put7 i l r a b (fun t => f t k)) := by
    unfold put7
    exact gt (gt (bound _) (bound _)) ((bound _).mono (Nat.le_succ _))
  by_cases known : a.known
  · simp only [down7,known,ite_true]
    exact (step _ _).mono (Nat.le_succ _)
  · simp only [down7,ite_eq_right known]
    exact gt (step _ _) (step _ _)

theorem two_keys (z : Staged) : Emits v 16 (earlyOrder z) := by
  let f : Block → Cmd Heap :=
    fun t k => early z.x z.held.win.root z.held.alt.root (attach z k) t
  have bound (t : Block) : Emits v 10 (f t) := early_resume z t
  have sub : Emits v 14 (fun k => z.insert fun t => f t k) := by
    unfold Staged.insert
    exact gt (plan7 bound _ _ _) (plan7 bound _ _ _)
  exact gt (alternative z) (sub.mono (by decide))

end Emits

/-- A single run result witnesses every possible attached continuation. -/
structure Run31 (i : Inventory31) (σ : Ranks 31) where
  staged : Staged
  buildLog : Log
  visitLog : Log
  output : Heap
  pre : Executes i.make (value σ) buildLog staged
  state : Prepared staged buildLog
  visit : Executes (earlyOrder staged) (value σ) visitLog output
  tests : visitLog.length ≤ 16
  valid : Valid (value σ) 4 output
  perm : output.keys.Perm (List.range 31)

namespace Run31

variable {i : Inventory31} {σ : Ranks 31} (u : Run31 i σ)

theorem actual : Executes (HeldVisit.program i) (value σ) (u.buildLog ++ u.visitLog) u.output :=
  u.pre.seq (f := earlyOrder) u.visit

theorem comparison_count (k : Heap → Prog) :
    (HeldVisit.program i k).cost (value σ) =
      u.buildLog.length + u.visitLog.length + (k u.output).cost (value σ) := by
  rw [u.actual.cost,List.length_append]

theorem exact_debt :
    (complete i).cost (value σ) = u.buildLog.length + u.visitLog.length + debt u.output := by
  rw [complete,u.comparison_count,(settlement u.valid).cost]

theorem exact_charge (k : Heap → Prog) :
    (HeldVisit.program i k).cost (value σ) =
      (HeldVisit.program i finish).cost (value σ) + (k u.output).cost (value σ) := by
  rw [u.comparison_count,u.comparison_count finish]
  simp only [finish,Prog.cost,add_zero]

end Run31

/-- The same endpoint is used when the continuation checks validity,
when it extracts the state, and when it pays the deferred costs. -/
theorem certify {i : Inventory31} (lab : i.labels.Perm (List.range 31)) (σ : Ranks 31) :
    Nonempty (Run31 i σ) := by
  classical
  obtain ⟨z,l,e,u,_⟩ := staged_build i (value σ) lab
  obtain ⟨a,m,step,bound⟩ := Emits.two_keys (v := value σ) z
  let ok := fun b : Heap => Valid (value σ) 4 b ∧ b.keys.Perm (List.range 31)
  let test := fun b : Heap => Prog.pure (if ok b then Tree.nil else leaf 0)
  have verify : Finish (value σ) (List.range 31) (fun t => t = .nil) 4 (List.range 31) test :=
    fun _ valid perm => ⟨ite_eq_left (show ok _ from ⟨valid,perm⟩),trivial⟩
  have sound := (program_valid lab σ verify).1
  have mark : Executes (HeldVisit.program i) (value σ) (l++m) a :=
    e.seq (f := earlyOrder) step
  change (HeldVisit.program i test).run (value σ) = Tree.nil at sound
  rw [mark.out] at sound
  change (if ok a then Tree.nil else leaf 0) = Tree.nil at sound
  have cert : ok a := by
    by_contra neg
    simp [neg,leaf] at sound
  exact ⟨⟨z,l,m,a,e,u,step,bound,cert.1,cert.2⟩⟩

def actualRun {i : Inventory31} (lab : i.labels.Perm (List.range 31)) (σ : Ranks 31) :=
  Classical.choice (certify lab σ)

def charge {i : Inventory31} (lab : i.labels.Perm (List.range 31))
    (f : Ranks 31 → Heap → ℝ) :=
  (∑ σ : Ranks 31, f σ (actualRun lab σ).output) / (Fintype.card (Ranks 31) : ℝ)

variable {i : Inventory31} (lab : i.labels.Perm (List.range 31))

/-- The subsequent program may depend on all marks and on the labels
created in both insertions. -/
theorem joint_charge (k : Heap → Prog) :
    mean 31 (HeldVisit.program i k) = mean 31 (HeldVisit.program i finish) +
      charge lab (fun σ z => (k z).cost (value σ)) := by
  rw [mean,mean,charge,← add_div,← Finset.sum_add_distrib]
  apply congrArg (fun z : ℝ => z / (Fintype.card (Ranks 31) : ℝ))
  apply Finset.sum_congr rfl
  intro σ _
  rw [(actualRun lab σ).exact_charge,Nat.cast_add]

theorem settlement_charge :
    mean 31 (complete i) =
      mean 31 (HeldVisit.program i finish) + charge lab (fun _ z => debt z) := by
  rw [complete,joint_charge lab]
  unfold charge
  simp only [(settlement (actualRun lab _).valid).cost]

end
end HeapBounds.HeldVisit

#print axioms HeapBounds.HeldVisit.Emits.two_keys
#print axioms HeapBounds.HeldVisit.certify
#print axioms HeapBounds.HeldVisit.joint_charge
#print axioms HeapBounds.HeldVisit.settlement_charge
