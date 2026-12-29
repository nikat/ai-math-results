import HeapBounds.PartnerStream

/-!
# Two meters for the 31-key stream

The first charges post-allocation comparisons. The second counts outputs
using any invariant test with values in the unit interval.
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

namespace Meter

variable (d : Bool) (τ : Ranks 31)

def active := d = true → local31.picked (value τ)

def count : ℕ :=
  if d then (actualRun local_labels τ).visitLog.length
  else (Posterior.Exact.Twin31.run inputs τ).postLog.length

def result : thirtyOne.S :=
  if d then read31 (actualRun local_labels τ).output
  else read31 (Posterior.Exact.Twin31.run inputs τ).output

def bid : Step thirtyOne.S 17 :=
  if d then Boundary.Paid.charged (actualRun local_labels τ).staged.ready.code
  else let z := (Posterior.Exact.Twin31.run inputs τ).stage
       Boundary.Paid.pair z.1.code z.2.code

def on (r : ℝ) := if active d τ then r else 0

theorem calculated (f : Price) :
    deviation d f τ =
      on d τ (count d τ) - on d τ (bid d τ).fee +
      (on d τ (f (result d τ)) - on d τ ((bid d τ).out.eval f)) := by
  cases d
  · simp only [deviation,Posterior.Exact.Transfer31.ordinary,Step.price,on,active,
      Bool.false_eq_true,false_implies,ite_true,count,ite_false,result,bid]
    ring
  · simp only [deviation,Posterior.Exact.Transfer31.held,Step.price,on,active,
      ite_true,true_implies,count,result,bid]
    split <;> ring

theorem counted : deviation d (fun _ => 0) τ = on d τ (count d τ) - on d τ (bid d τ).fee := by
  rw [calculated,Dist.const,sub_self,add_zero]

theorem zero : Related r31.state (fun _ => (0:ℝ)) (fun _ => 0) := fun _ _ _ => rfl

theorem sampled {f : Price} (rel : Related r31.state f f) :
    Balanced (observed d) (fun σ =>
      on d σ (f (result d σ)) - on d σ ((bid d σ).out.eval f)) := by
  intro σ
  have eq (x) : on d x (f (result d x)) - on d x ((bid d x).out.eval f) =
      deviation d f x - deviation d (fun _ => 0) x := by
    rw [calculated d x f,counted,add_sub_cancel_left]
  simp only [eq,sum_sub_distrib,centered d rel σ,centered d zero σ,sub_self]

theorem small_on {c x y : ℝ} (a : x ∈ Set.Icc 0 c) (b : y ∈ Set.Icc 0 c) :
    |on d τ x - on d τ y| ≤ c := by
  unfold on
  split
  · rw [abs_le]
    exact ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩
  · rw [sub_self,abs_zero]
    exact a.1.trans a.2

theorem count_le : (count d τ : ℝ) ∈ Set.Icc (0:ℝ) (17:ℕ) := by
  refine ⟨by positivity,?_⟩
  norm_cast
  unfold count
  split
  · exact (actualRun local_labels τ).tests.trans (by decide)
  · exact (Posterior.Exact.Twin31.run inputs τ).tests.trans (by decide)

def fee : Meter where
  paid d τ := on d τ (count d τ)
  price d τ := on d τ (bid d τ).fee
  net := by
    intro d
    have a := centered d zero
    unfold Balanced at *
    simpa only [counted] using a
  bound := (17:ℕ)
  pos := by positivity
  small d τ := small_on d τ (count_le d τ) (bid d τ).cap

def mark (f : Price) (rel : Related r31.state f f) (unit : ∀ x, f x ∈ Set.Icc 0 1) :
    Meter where
  paid d τ := on d τ (f (result d τ))
  price d τ := on d τ ((bid d τ).out.eval f)
  net d := sampled d rel
  bound := 1
  pos := by norm_num
  small d τ := small_on d τ (unit _) ((bid d τ).out.bounds unit)

end Meter

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Meter.fee
#print axioms HeapBounds.HeldSites.Calendar.Meter.mark
