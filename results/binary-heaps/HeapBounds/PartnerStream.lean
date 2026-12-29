import HeapBounds.PartnerExterior
import HeapBounds.Sequential

/-!
# Actual sequential stream from disjoint choices

At each step previous errors are stable under replacing the current block
with another block consistent with its observation. This gives a conditional
price identity for arbitrary orderings determined by the allocation book.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section

open Finset

structure Series where
  atSlot : ∀ k, Fin (2^k) → Branch k
  valid : ∀ k i, Predictable (atSlot k i)
  separate : ∀ k i j, i ≠ j → Separate (atSlot k i) (atSlot k j)

structure Meter where
  paid : Reading
  price : Reading
  net : BalancedTest (fun d τ => paid d τ - price d τ)
  bound : ℝ
  pos : 0 ≤ bound
  small : ∀ d τ, |paid d τ - price d τ| ≤ bound

namespace Series

variable (p : Series) (m : Meter)

def realized (k : ℕ) (i : Fin (2^k)) (s : Sample k) :=
  32 * sample (p.atSlot k i) m.paid s

def predicted (k : ℕ) (i : Fin (2^k)) (s : Sample k) :=
  32 * sample (p.atSlot k i) m.price s

def residual (k : ℕ) (i : Fin (2^k)) (s : Sample k) :=
  p.realized m k i s - p.predicted m k i s

def past (k : ℕ) (i : Fin (2^k)) (s : Sample k) :=
  fun j : Fin (2^k) => if j < i then p.residual m k j s else 0

theorem same {k : ℕ} {i : Fin (2^k)} {s t : Sample k} {q : Slot k} {d : Bool}
    (hit : p.atSlot k i s = some (q,d)) (outside : Exterior q s t)
    (rec' : Recorded q s t d) : p.past m k i s = p.past m k i t := by
  funext j
  by_cases h : j < i
  · have fixed := stable_choice (p.valid k i) (p.valid k j) (p.separate k i j (ne_of_gt h))
        hit outside rec'
    simp only [past,residual,realized,predicted,(fixed m.paid).2,(fixed m.price).2]
  · simp [past,h]

theorem scale (k : ℕ) (i : Fin (2^k)) (s : Sample k) :
    p.residual m k i s =
      32 * sample (p.atSlot k i) (fun d τ => m.paid d τ - m.price d τ) s := by
  cases h : p.atSlot k i s <;> simp [sample,realized,predicted,residual,h,mul_sub]

def stream : Inventory.Stream where
  H k _ := Fin (2^k) → ℝ
  history := p.past m
  paid := p.realized m
  price := p.predicted m
  localLaw := by
    intro k i h
    let W := Regroup.onHistory (fun _ => 1) (p.past m k i) h
    have mW : Priceable (p.atSlot k i) W := by
      intro s t q d a b u
      by_cases ht : p.past m k i t = h <;> simp [W,Regroup.onHistory,p.same m a b u,ht]
    have e := congrArg (fun r : ℝ => 32*r) (substitution (p.valid k i) mW m.net)
    rw [mul_zero,mul_sum] at e
    unfold Regroup.expect
    rw [← sub_eq_zero,← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl ?_) e
    intro s _
    change W s * _ - W s * _ = _
    rw [← mul_sub,← residual,p.scale]
    ring
  previous := by
    intro k i j h
    exact ⟨fun x => x i,fun s => (ite_eq_left h).symm⟩
  bound := 32*m.bound
  bounded := by
    intro k i s
    rw [← residual,p.scale,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<32)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    cases h : p.atSlot k i s with
    | none => simp [sample,h,m.pos]
    | some r => exact (by simpa [sample,h] using m.small r.2 (r.1.ranks s))

end Series

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Series.stream
