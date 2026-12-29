import HeapBounds.HeldAgreement

/-!
# Physical left-right order and ledger order

The price model places the two children of a plain ready fifteen in
code order. A comparison program need not store them in this order.
A surviving guard of type A leaves the partner untouched, so a test
which observes the storage order can distinguish the two laws.
-/
namespace HeapBounds.HeldVisit.Storage
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Truncation.Concrete
open HeapBounds.OrdinaryFifteen (down7_spec)
open Encoding Finset
open scoped Classical
noncomputable section

def detects (o : fifteen.S) : thirtyOne.S → Prop
  | .inl (.e false _ y) => y = o
  | _ => False

def probe (o : fifteen.S) (a : thirtyOne.S) : ℝ := if detects o a then 1 else 0

def readout (o : fifteen.S) (a : Heap) : Prog :=
  .pure (if detects o (read31 a) then leaf 0 else .nil)

variable {v : Val} {o : fifteen.S} {a b : Heap} {k : Sink}

theorem test {x y : ℕ} {p q : Prog} (l : p.run v = .nil) (r : q.run v = .nil) :
    (greater x y p q).run v = .nil := by rw [greater_run,l,r,ite_self]

theorem expose_nil {m : Mark} {f : Heap → Heap → Prog}
    (h : ∀ a b, (f a b).run v = .nil) :
    (expose m a b f).run v = .nil := by
  unfold expose
  split
  · exact h _ _
  · exact test (h _ _) (h _ _)

theorem ascent_nil {x r : ℕ} {m : Mark} {vac : Bool}
    (h : ∀ t a, (k t a).run v = .nil) :
    (ascent x r vac m a b k).run v = .nil := by
  unfold ascent
  split
  · exact h _ _
  · exact test (h _ _) (h _ _)

theorem visits {x d : ℕ} {vac delay : Bool} (h : ∀ t a, (k t a).run v = .nil) :
    (ordinary x delay d vac a k).run v = .nil := by
  induction d generalizing a vac k with
  | zero => exact h _ _
  | succ d ih =>
    cases a with
    | tip i => exact h _ _
    | node r m a b =>
      cases d with
      | zero =>
        rw [ordinary,atTriple]
        split
        · exact test (test (h _ _) (h _ _)) (h _ _)
        · apply expose_nil
          intro i j
          exact test (ascent_nil h) (h _ _)
      | succ d =>
        rw [ordinary]
        apply expose_nil
        intro i j
        apply ih
        intro t z
        cases t with
        | high => exact ascent_nil h
        | low | issue => exact h _ _

theorem node {r : ℕ} {m : Mark} (h : m = .E0 → read15 b ≠ o) :
    (readout o (.node r m a b)).run v = .nil := by
  have ne : ¬detects o (read31 (.node r m a b)) := by
    cases m
    case E0 => exact h rfl
    all_goals exact id
  rw [readout,Prog.run,ite_eq_right ne]

theorem direct {y : ℕ} : (directed y a b (readout o)).run v = .nil := by
  unfold directed
  apply visits
  intro t z
  cases t <;> exact node (by simp)

theorem guarded {y : ℕ} {flag : Bool} (h : flag = false → read15 b ≠ o) :
    (guardFill y flag a b (readout o)).run v = .nil := by
  unfold guardFill
  apply visits
  intro t z
  cases t <;> cases flag <;> simp only [ite_true,Bool.false_eq_true,ite_false]
  · exact test (node (fun _ => h rfl)) (node (fun _ => h rfl))
  · exact test (node (by simp)) (test (node (by simp)) (node (by simp)))
  all_goals exact node (by simp)

theorem side {x y : ℕ} {flag : Bool} {w r : Block} :
    (partnerInsert x y flag a w r (readout o)).run v = .nil := by
  unfold partnerInsert
  apply visits
  intro t z
  cases t with
  | high => exact test (guarded (by simp)) direct
  | low | issue => exact direct

theorem partner_nil (z : Staged) : (partner z (readout o)).run v = .nil := by
  unfold partner
  dsimp only
  split
  · exact side
  unfold exposeReady
  dsimp only
  split
  · split <;> exact side
  · apply test <;> split <;> exact side

theorem ordinary_nil (z : Staged) (ne : read15 (.ready z.ready) ≠ o) :
    (ordinaryOrder z (readout o)).run v = .nil := by
  let f := regular z.x z.held.win.root z.held.alt.root (attach z (readout o))
  have done (t : Block) : (f t).run v = .nil := by
    unfold f regular
    split
    · exact test (guarded (fun _ => ne)) (test direct direct)
    · exact direct
  have down (a b : Triple) : (OrdinaryFifteen.down7 z.x a b f).run v = .nil := by
    obtain ⟨t,_,out,_⟩ := down7_spec z.x a b f v
    exact out.trans (done t)
  exact test (partner_nil z) (test (down _ _) (down _ _))

variable {i : Inventory31} (lab : i.labels.Perm (List.range 31))
    {h : Log} {z : Staged} {σ : Ranks 31} (exec : Executes i.make (value σ) h z)
    (u : Prepared z h)

include u in
theorem actual_zero (ne : read15 (.ready z.ready) ≠ o) :
    (actualStep lab (paths 31 (i.make stop) h) (cut_nonempty exec)).out.eval (probe o) = 0 := by
  let s := paths 31 (i.make stop) h
  change (∑ τ ∈ s, probe o (read31 (actualRun lab τ).output)) / (s.card : ℝ) = 0
  rw [div_eq_zero_iff]
  left
  apply sum_eq_zero
  intro τ ht
  obtain ⟨_,e,_⟩ := same_marked lab exec u ht
  have a := ordinary_nil (v := value τ) z ne
  rw [e.out,readout,Prog.run] at a
  have t : ¬detects o (read31 (actualRun lab τ).output) := by
    intro d
    rw [ite_eq_left d] at a
    contradiction
  exact ite_eq_right t

theorem nonneg (q : Truncation.Concrete.Dist thirtyOne.S) : 0 ≤ q.eval (probe o) :=
  (q.bounds (a := 0) (b := 1) (f := probe o) (by
    intro s
    unfold probe
    split <;> simp)).1

theorem positive_mix {q r : Truncation.Concrete.Dist thirtyOne.S} {p : Prob}
    (pos : 0 < p.val) (l : 0 < q.eval (probe o)) :
    0 < (Dist.mix p q r).eval (probe o) :=
  add_pos_of_pos_of_nonneg (mul_pos pos l)
    (mul_nonneg (sub_nonneg.mpr p.ok.2) (nonneg r))

theorem guard_pos (a : fifteen.Known) :
    0 < (Boundary.fill31 (.e false a o)).eval (probe o) := by
  change 0 < (Dist.mix (Prob.reciprocal 31)
    (((thirtyOne.J true (.e false a o)).map Sum.inl).out)
    (thirtyOne.K true (.e false a o)).out).eval (probe o)
  apply positive_mix (by norm_num [Prob.reciprocal])
  change 0 < (fifteen.J true a).out.eval
    (fun z => probe o (.inl (.e false z o)))
  have eq (z : fifteen.Known) : probe o (.inl (.e false z o)) = 1 :=
    ite_eq_left (show detects o (.inl (.e false z o)) from rfl)
  simp only [eq,Dist.const,zero_lt_one]

set_option maxHeartbeats 750000 in
theorem paid_pos (c : ℕ) :
    0 < (Boundary.Paid.charged c).out.eval (probe (Boundary.code c)) := by
  rw [Boundary.Paid.charged_out]
  unfold Boundary.heldOutput
  dsimp only
  apply positive_mix (by norm_num [Prob.ratio])
  unfold Boundary.onT
  apply positive_mix (by norm_num [Prob.reciprocal])
  let x := Boundary.sevenOf 2
  let a : fifteen.Known := .d (Boundary.sevenOf 0) x
  change 0 < Prob.half.combine
    ((Boundary.fill31 (.e false a (Boundary.code c))).eval (probe (Boundary.code c)))
    ((Boundary.fill31 (.e false a (Boundary.code c))).eval (probe (Boundary.code c)))
  rw [Boundary.Paid.eqAvg]
  exact guard_pos a

include u in
theorem distinguishes (ne : read15 (.ready z.ready) ≠ Boundary.code z.ready.code) :
    actualStep lab (paths 31 (i.make stop) h) (cut_nonempty exec) ≠
      Boundary.Paid.charged z.ready.code := by
  intro eq
  have zero := actual_zero lab exec u ne
  rw [eq] at zero
  exact (paid_pos _).ne' zero

/-- A witness using four sevens, two of them selected for holding.
All keys are distinct, with rank equal to the label. -/
def example31 : Inventory31 where
  x := 1
  y := 0
  a := ⟨2,3,6,4,5,7,8⟩
  b := ⟨9,10,13,11,12,14,15⟩
  partner := ⟨28,⟨16,17,20,18,19,21,22⟩,⟨23,24,27,25,26,29,30⟩⟩

theorem example_labels : example31.labels.Perm (List.range 31) := by decide

def flag (z : Staged) : Bool :=
  !z.ready.known && !z.ready.first.known && z.ready.first.first.known &&
    !z.ready.first.other.known && kind z.ready.other == 2 &&
    kind z.held.win == 2 && kind z.held.alt == 2

def mark (z : Staged) := Prog.pure (if flag z then .nil else leaf 0)

theorem example_path :
    (example31.make mark).run (value (Equiv.refl (Fin 31))) = .nil := by rfl

theorem flags {z : Staged} (t : flag z) :
    z.ready.code = 13 ∧ read15 (.ready z.ready) ≠ Boundary.code z.ready.code := by
  simp only [flag,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨l,m⟩,a⟩,b⟩,c⟩,_⟩,_⟩ := t
  have first : kind z.ready.first = 3 := by rw [kind,m,a,b]; rfl
  have r : z.ready.code = 13 := by rw [Ready.code,l,first,c]; rfl
  refine ⟨r,?_⟩
  rw [r,Heap.ready,l,Heap.seven,m,Heap.triple,a]
  change seven.unknown (triple.unknown (.inl ()) _ ) _ ≠
    seven.unknown (triple.unknown (.inr ()) (.inr ())) (Boundary.sevenOf 3)
  intro eq
  cases eq

theorem example_picked : example31.picked (value (Equiv.refl (Fin 31))) := by
  exact ⟨rfl,rfl⟩

/-- Even on a selected 2/2 pair with an admissible code 13 partner,
one cannot identify raw oriented state distributions at every cut. -/
theorem code13_counterexample :
    ∃ h z, ∃ exec : Executes example31.make (value (Equiv.refl (Fin 31))) h z,
    Prepared z h ∧ kind z.held.win = 2 ∧ kind z.held.alt = 2 ∧ z.ready.code = 13 ∧
      actualStep example_labels (paths 31 (example31.make stop) h) (cut_nonempty exec) ≠
        Boundary.Paid.charged 13 := by
  obtain ⟨a,g,e,prepared,sel⟩ := staged_build example31
    (value (Equiv.refl (Fin 31))) example_labels
  have r := example_path
  rw [e.out,mark,Prog.run] at r
  have test : flag a := by
    by_contra n
    rw [ite_eq_right n] at r
    contradiction
  obtain ⟨code,ne⟩ := flags test
  obtain ⟨m,n⟩ := sel example_picked
  refine ⟨g,a,e,prepared,m,n,code,?_⟩
  rw [← code]
  exact distinguishes example_labels e prepared ne

end
end HeapBounds.HeldVisit.Storage
#print axioms HeapBounds.HeldVisit.Storage.distinguishes
#print axioms HeapBounds.HeldVisit.Storage.code13_counterexample
