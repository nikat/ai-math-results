import HeapBounds.PhysicalAfter
import HeapBounds.PhysicalCommand
import HeapBounds.UpperOutput

/-! Arbitrary continuations priced on the actual labelled 63-key groups are charged on the original rank sample. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Truncation Truncation.Concrete Truncation.Concrete.Boundary Upper Upper.Realization
open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open scoped Classical
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest
open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Sorting.Parents.Tickets
local instance : Fintype State := alphabet
set_option linter.concreteInstances false
attribute [local instance] Routed.states Routed.starts

variable {k : ℕ} [LinearOrder State]


abbrev objective (k : ℕ) := target k (2^k-1)
variable (w : List Out63 → Prog) (f : List layer5.S → ℝ)
def follow63 (s : Sample k) := (batch63 s).code w

def Priced (k : ℕ) (w : List Out63 → Prog) (f : List layer5.S → ℝ) : Prop :=
  ∀ z : List Out63, z.length = 2^k/64 → (objective k).Paid (after63 k z) (w z) (f (z.map pass63.mark))

variable (hk : 6 ≤ k) (hw : Priced k w f)

include hw in
theorem follow_paid (s : Sample k) :
    (objective k).Paid (batch63 s).before (follow63 w s)
      ((batch63 s).fee + (batch63 s).law.eval f) := by
  refine pass63.correct_length (jobs63 s) (objective k) (background63 k) w f ?_
  intro z h
  exact hw z (by simpa only [jobs63,List.length_ofFn] using h)

include hk hw in
theorem follow_ok (s : Sample k) : (objective k).correct s (follow63 w s) := by
  have m : s ∈ ranks (2^k-1) (batch63 s).before := by rw [rank_set63 s hk]; exact seen_all _
  exact ((follow_paid w f hw s) (batch_lab hk s)).1 _ m

include hk hw in
theorem follow_sum :
    (∑ s : Sample k, ((follow63 w s).cost (value s) : ℝ)) =
      ∑ s : Sample k, ((batch63 s).fee + f (marks63 s)) := by
  apply sum_rows (by omega)
  intro s
  have lab := batch_lab hk s
  let d := ranks (2^k-1) (batch63 s).before
  have fee : (∑ t ∈ d, ((follow63 w s).cost (value t) : ℝ)) =
      d.card * ((batch63 s).fee + (batch63 s).law.eval f) :=
    ((follow_paid w f hw s) lab).2
  have tail : (∑ t ∈ d, f (pass63.marks (jobs63 s) (value t))) =
      d.card * (batch63 s).law.eval f :=
    pass63.price_law (background63 k) (jobs63 s) (positive63 hk) lab f
  have post : (∑ t ∈ d, ((batch63 s).fee + f (pass63.marks (jobs63 s) (value t)))) =
      d.card * ((batch63 s).fee + (batch63 s).law.eval f) := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,tail,mul_add]
  have eq := fee.trans post.symm
  unfold d at eq
  rw [rank_set63 s hk] at eq
  refine (sum_congr rfl ?_).trans (eq.trans (sum_congr rfl ?_))
  · intro t h
    simp only [follow63,batch63,same_jobs t (seen_row (by omega) h)]
  · intro t h
    simp only [batch63,marks63,same_jobs t (seen_row (by omega) h)]

def route63 (z : Matching.Top k → l.Group) : Prog :=
  if h : ∃ s : Sample k, row s = z then follow63 w h.choose else .pure .nil

theorem route63_eq (s : Sample k) : route63 w (row s) = follow63 w s := by
  have h : ∃ t : Sample k, row t = row s := ⟨s,rfl⟩
  simp only [route63,dite_eq_left h,follow63,batch63,same_jobs _ h.choose_spec]

end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.follow_sum
