import HeapBounds.PartnerCodes

/-!
# Price law for actual pairs of scheduled rows

The two programs operate on the original relative ranks of each
matched site. For a weight determined by all seven-key types and
all ordinary codes, the total charge and invariant output tests
agree with the respective canonical steps.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section

open Finset Encoding
open HeapBounds.HeldVisit.Posterior.Exact (Price)
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Swap

variable {k : ℕ} (p : Slot k) (d : Bool)

def Slot.output (s : Sample k) : Heap :=
  if d then (actualRun local_labels (p.ranks s)).output
  else (Posterior.Exact.Twin31.run inputs (p.ranks s)).output

def Slot.charge (s : Sample k) : ℕ :=
  if d then (actualRun local_labels (p.ranks s)).visitLog.length
  else (Posterior.Exact.Twin31.run inputs (p.ranks s)).postLog.length

def Slot.step (s : Sample k) : Step thirtyOne.S 17 :=
  let b := readCode (Allocation.row s p.j)
  if d then Boundary.Paid.charged b else Boundary.Paid.pair (readCode (Allocation.row s p.i)) b

def Slot.cost (f : Price) (s : Sample k) :=
  (p.charge d s : ℝ) + f (read31 (p.output d s))

def deviation (d : Bool) (f : Price) :=
  if d then Posterior.Exact.Transfer31.held local_labels f
  else Posterior.Exact.Transfer31.ordinary inputs f

theorem centered {f : Price} (rel : Related r31.state f f) :
    Balanced (observed d) (deviation d f) := by
  cases d
  · exact Posterior.Exact.Transfer31.ordinary_law inputs rel
  · exact Posterior.Exact.Transfer31.held_law local_labels rel

theorem enabled_eq (hk : 4 ≤ k) (s : Sample k) (on : p.enabled d s) (f : Price) :
    p.cost d f s - (p.step d s).price f = deviation d f (p.ranks s) := by
  cases d
  · obtain ⟨a,b⟩ := pair_codes p s
    simp only [deviation,Bool.false_eq_true,ite_false,Posterior.Exact.Transfer31.ordinary,a,b]
    rfl
  · simp only [deviation,ite_true,Posterior.Exact.Transfer31.held,held_active hk p s on,
      held_code p s]
    rfl

theorem weighted (hk : 4 ≤ k) {f : Price} (rel : Related r31.state f f)
    (W : Sample k → ℝ) (w : AllocationWeight p d W) :
    (∑ s, p.cost d f s * W s) = ∑ s, (p.step d s).price f * W s := by
  rw [← sub_eq_zero,← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl ?_) (substitute p d _ (centered d rel) W w)
  intro s _
  rw [← sub_mul]
  by_cases on : p.enabled d s
  · rw [enabled_eq p d hk s on]
    rfl
  · simp only [w.1 s on,mul_zero]

theorem fees (hk : 4 ≤ k) (W : Sample k → ℝ) (w : AllocationWeight p d W) :
    (∑ s, (p.charge d s : ℝ) * W s) = ∑ s, (p.step d s).fee * W s := by
  have z : Related r31.state (fun _ => 0) (fun _ => 0) := fun _ _ _ => rfl
  simpa only [Slot.cost,Step.price,Dist.const,add_zero] using weighted p d hk z W w

theorem output (hk : 4 ≤ k) {f : Price} (rel : Related r31.state f f)
    (W : Sample k → ℝ) (w : AllocationWeight p d W) :
    (∑ s, f (read31 (p.output d s)) * W s) = ∑ s, (p.step d s).out.eval f * W s := by
  have m := weighted p d hk rel W w
  simp only [Slot.cost,Step.price,add_mul,sum_add_distrib,fees p d hk W w] at m
  exact add_left_cancel m

theorem settled (hk : 4 ≤ k) (W : Sample k → ℝ) (w : AllocationWeight p d W) :
    (∑ s, ((p.charge d s : ℝ) + debt (p.output d s)) * W s) =
      ∑ s, (p.step d s).price thirtyOne.finish * W s := by
  have valid (s : Sample k) : Valid (value (p.ranks s)) 4 (p.output d s) := by
    unfold Slot.output
    split
    · exact (actualRun local_labels _).valid
    · exact (Posterior.Exact.Twin31.run inputs _).valid
  simpa only [Slot.cost,price31 (valid _)] using weighted p d hk law31.finish W w

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.weighted
#print axioms HeapBounds.HeldSites.Calendar.fees
#print axioms HeapBounds.HeldSites.Calendar.output
#print axioms HeapBounds.HeldSites.Calendar.settled
