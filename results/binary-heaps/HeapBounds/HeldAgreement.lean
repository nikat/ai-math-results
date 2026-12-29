import HeapBounds.HeldRows

/-!
# Comparing the two conditional tables

The physical and the paid steps use exactly the same outer operations.
Only rows selected by the observed code enter the price. This reduces
joint price comparison to the local calls with a fixed insertion range
and a specified winning side.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Boundary
open HeapBounds.Inventory.Lower (dCode uCode)
open Encoding
noncomputable section

def predicted (a : fifteen.Known) (o : fifteen.S) (delay : Bool) : TripleRow :=
  let hi := (fifteen.J delay a).tests 1
  let lo := (fifteen.K delay a).lift (w := 7) (by decide)
  ⟨hi.bind (fun x => Paid.vacant (.e true x o)),
    hi.bind (fun x => Paid.vacant (.d o (.inl x))),
    lo.bind (fun x => Paid.vacant (.d o x))⟩

def prediction (j k : ℕ) : TripleRow :=
  let v : seven.Directed := .d (sevenOf j) (sevenOf k)
  if j = 2 then predicted held (.inl v) true else predicted v (.inl held) (j == 3)

def planned (z : Staged) : Table :=
  let o := code z.ready.code
  let a := kind z.ready.first
  let b := kind z.ready.other
  { highT := ((fifteen.J false held).bind fun x => Paid.vacant (.e false x o)).lift (by decide)
    lowT := ((fifteen.K false held).bind fun x => Paid.vacant (.d x o)).lift (by decide)
    skip := predicted held o true
    left := prediction a b
    right := prediction b a }

theorem orient_plan (j k : ℕ) : (prediction j k).run = Paid.orient j k := by
  unfold prediction Paid.orient
  dsimp only
  split <;> rfl

theorem half_swap {S : Type} {m : ℕ} (x y : Step S m) :
    Step.mix Prob.half x y = Step.mix Prob.half y x := by
  apply step_ext
  intro f
  rw [Step.mix_price,Step.mix_price]
  simp only [Prob.combine,Prob.half,Prob.reciprocal]
  push_cast
  ring

theorem digits (r : Ready) :
    (r.code % 25 / 5, r.code % 5) =
      if r.known then (kind r.first,kind r.other)
      else (min (kind r.first) (kind r.other),max (kind r.first) (kind r.other)) := by
  have a := kind_lt r.first
  have b := kind_lt r.other
  unfold Ready.code uCode dCode
  split <;> simp only [Prod.mk.injEq] <;> omega

theorem u_plan (z : Staged) : (planned z).u z.ready.code = Paid.alt z.ready.code := by
  let a := kind z.ready.first
  let b := kind z.ready.other
  unfold Table.u Paid.alt
  dsimp only
  by_cases skip : z.ready.code = 18
  · simp only [skip,ite_true]
    change (predicted held (code z.ready.code) true).run = Paid.uStep held (code 18) true
    rw [skip]
    rfl
  simp only [ite_eq_right skip]
  have c := digits z.ready
  by_cases small : z.ready.code < 25
  · have lost := (unexposed _).mp small
    simp only [lost,Bool.false_eq_true,ite_false,Prod.mk.injEq] at c
    simp only [ite_eq_left small,planned,orient_plan,c.1,c.2]
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,half_swap]
  · have dir : z.ready.known := by
      cases t : z.ready.known with
      | true => rfl
      | false => exact False.elim (small ((unexposed _).mpr t))
    simp only [dir,ite_true,Prod.mk.injEq] at c
    simp only [ite_eq_right small,planned,orient_plan,c.1,c.2]

theorem planned_eq (z : Staged) :
    (planned z).run z.ready.code = Paid.charged z.ready.code := by
  rw [Table.run,u_plan]
  rfl

def diff (a b : Row) (f : thirtyOne.S → ℝ) := a.price f - b.price f

def TripleRow.diff (a b : TripleRow) (f : thirtyOne.S → ℝ) :=
  (Prob.reciprocal 30).combine (Posterior.diff a.guard b.guard f)
    ((Prob.reciprocal 15).combine (Posterior.diff a.middle b.middle f)
      (Posterior.diff a.low b.low f))

def Table.diff (a b : Table) (c : ℕ) (f : thirtyOne.S → ℝ) :=
  let t := (Prob.reciprocal 30).combine
    (Posterior.diff a.highT b.highT f) (Posterior.diff a.lowT b.lowT f)
  let l := a.left.diff b.left f
  let r := a.right.diff b.right f
  tWeight.combine t
    (if c = 18 then a.skip.diff b.skip f else if c < 25 then Prob.half.combine l r else l)

theorem combine_diff (p : Prob) (a b c d : ℝ) :
    p.combine a b - p.combine c d = p.combine (a-c) (b-d) := by
  unfold Prob.combine
  ring

theorem TripleRow.gap (a b : TripleRow) (f : thirtyOne.S → ℝ) :
    a.run.price f - b.run.price f = a.diff b f := by
  simp only [run,Step.mix_price,combine_diff,TripleRow.diff,Posterior.diff]

theorem Table.gap (a b : Table) (c : ℕ) (f : thirtyOne.S → ℝ) :
    (a.run c).price f - (b.run c).price f = a.diff b c f := by
  rw [Table.price,Table.price,add_sub_add_left_eq_sub,combine_diff]
  unfold Table.t Table.u Table.diff
  dsimp only
  split_ifs <;> simp only [Step.mix_price,combine_diff,TripleRow.gap,Posterior.diff]

variable {i : Inventory31} (lab : i.labels.Perm (List.range 31))
    {h : Log} {z : Staged} {σ : Ranks 31} (exec : Executes i.make (value σ) h z)
    (u : Prepared z h)

/-- The exact remaining price discrepancy. No contribution is lost
to the early order, root selection, inspection, or insertion slots. -/
theorem discrepancy (f : thirtyOne.S → ℝ) :
    (actualStep lab (paths 31 (i.make stop) h) (cut_nonempty exec)).price f -
        (Paid.charged z.ready.code).price f =
      (physical lab (u.frame (reach exec u stop)) z).diff (planned z) z.ready.code f := by
  rw [reconstructed lab u exec,← planned_eq z,Table.gap]

theorem agreement_iff :
    actualStep lab (paths 31 (i.make stop) h) (cut_nonempty exec) =
      Paid.charged z.ready.code ↔
    ∀ f, (physical lab (u.frame (reach exec u stop)) z).diff (planned z) z.ready.code f = 0 := by
  constructor
  · intro e f
    rw [← discrepancy lab exec u f,e,sub_self]
  · intro e
    exact step_ext (fun f => sub_eq_zero.mp ((discrepancy lab exec u f).trans (e f)))

theorem fee_discrepancy :
    (actualStep lab (paths 31 (i.make stop) h) (cut_nonempty exec)).fee -
        Inventory.Lower.ThirtyOne.fee z.ready.code =
      (physical lab (u.frame (reach exec u stop)) z).diff (planned z) z.ready.code (fun _ => 0) := by
  simpa only [Step.price,Dist.const,add_zero,Paid.per_code _ (ready_lt z.ready)] using
    discrepancy lab exec u (fun _ => 0)

end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.planned_eq
#print axioms HeapBounds.HeldVisit.Posterior.agreement_iff
#print axioms HeapBounds.HeldVisit.Posterior.fee_discrepancy
