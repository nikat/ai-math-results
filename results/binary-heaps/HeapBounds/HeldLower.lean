import HeapBounds.HeldDecision

/-!
# Alignment of the lower T row with the kernel

On either result of each of the first two comparisons the further
price is identical. The remaining three slots match K followed by the
ordinary vacant fill, with the second charge on its own output.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section
namespace Exact
open HeapBounds.OrdinaryFifteen (down7 put7)
open Encoding
open Boundary (u d)
open HeapBounds.Truncation.Concrete.Swap

namespace Insert
open Boundary (sevenOf held)

variable {s : Sample} {t : Staged} {a c : Triple} {m : ℕ}

theorem question {l r : Cmd Heap} {f : Price} {m : ℝ} {s : Sample} {i j : ℕ}
    (a : Means (high s i j) l f m) (b : Means (low s i j) r f m) :
    Means s (fun k => greater i j (l k) (r k)) f (1+m) :=
  Means.both i j (Means.gt (fun _ h => (mem_filter.mp h).2) a)
    (Means.le (fun _ h => (mem_filter.mp h).2) b)

def piece (t : Staged) (a c : Triple) : Cmd Heap :=
  fun k => down7 t.x a c (fun w => UpperT.pass t w k)

theorem ordered (d : Inner s t.x t.y t.held.win.root t.held.alt t.ready a c true)
    (ha : a.known = false) (hc : c.known = false) (hb : kind t.held.alt = 2) (f : Price) :
    Means s (piece t a c) f (1 + slots (state15 t.ready) f) := by
  obtain ⟨l,r⟩ := sorts d ha
  unfold piece down7
  rw [ha]
  exact question (sorted (t:=t) l rfl hc hb f 7) (sorted (t:=t) r rfl hc hb f 7)

def execute (t : Staged) : Cmd Heap :=
  fun k => t.insert (fun w => UpperT.pass t w k)

theorem formed (d : Inner s t.x t.y t.held.win.root t.held.alt t.ready
      t.held.win.first t.held.win.other t.held.win.known)
    (hw : kind t.held.win = 2) (hb : kind t.held.alt = 2) (f : Price) :
    Means s (execute t) f (1 + (1 + slots (state15 t.ready) f)) := by
  obtain ⟨k,g,n⟩ := UpperT.two _ hw
  rw [k] at d
  obtain ⟨l,r⟩ := faces d
  exact question (ordered (t:=t) l g n hb f) (ordered (t:=t) r n g hb f)

def tab (o : fifteen.S) : Row :=
  ((fifteen.K false held).bind fun x => Boundary.Paid.vacant (.d x o)).lift (by decide)

theorem ledger (o : fifteen.S) (f : Price) :
    (tab o).price f = 1 + (1 + slots o f) := by
  let p := Prob.reciprocal 7
  let q := Prob.reciprocal 3
  let g := fun v => vacant (seven.unknown v (sevenOf 2)) o f
  let a := triple.orderedL false u u
  change (((fifteen.K false held).bind
    fun x => Boundary.Paid.vacant (.d x o))).price f = _
  rw [Step.bind_price]
  change (Step.mix Prob.half a a).fee + (1:ℕ) +
    (Step.mix Prob.half a a).out.eval g = _
  erw [mixCost a a g,Boundary.Paid.eqAvg]
  change 1 + (p.combine (0 + (3:ℕ) + (1:ℕ))
    (q.combine (0 + (3:ℕ)) (0 + (2:ℕ))) +
    p.combine (g (sevenOf 0)) (q.combine (g (triple.unknown d u)) (g (sevenOf 2)))) = _
  simp only [p,q,g,slots,pay,Prob.combine]
  push_cast
  ring

theorem tab_access {x y : fifteen.S} (q : r15.state x y) :
    Agree r31.state (tab x) (tab y) := by
  apply Agree.lift
  apply (Agree.refl _).bind
  intro a b h
  subst b
  apply law31.vacant
  apply Pattern.Dir.d _ q
  have g := Storage.refl31 (fifteen.dir a x)
  change r15.output (.inl (.d a x)) (.inl (.d a x)) at g
  cases g with
  | l t =>
    cases t with
    | d s _ => exact s

end Insert
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Insert.formed
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Insert.ledger
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Insert.tab_access
