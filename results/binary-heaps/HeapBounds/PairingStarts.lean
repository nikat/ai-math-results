import HeapBounds.PairingPropagation
import HeapBounds.SortingOutput

/-! A ready list has all the hypotheses for the finite variance
calculation, and its normalized expected surcharge is the price
forecast plus the actual mean of the remaining passes. -/
namespace HeapBounds.Upper.Wake
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Forest
open Inventory Inventory.Lower Inventory.Lower.Sorting Inventory.Pairing Policy
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option Elab.async false
set_option pp.maxSteps 3000

variable {s : Shelf} {k d : ℕ} {rs : List ℕ}

@[instance_reducible] def marksFinite (s : Shelf) (e : Level.Alphabet s.live.a) : Fintype (Mark s) := by
  let _ : Fintype Kind := ⟨{.free,.keep,.left,.designated}, by intro i; cases i <;> simp⟩
  let _ : Level.Alphabet (s.live.a.upper s.live.e) := Level.Alphabet.upper s.live.a s.live.e
  let _ : Fintype s.live.a.Next := Level.states (s.live.a.upper s.live.e)
  unfold Mark
  infer_instance

namespace Rule

variable [Fintype s.live.a.S] [LinearOrder s.live.a.S] (r : Rule s)
    {xs : Sample k → List (Row s (d+1))}

structure Starts (r : Rule s) (rs : List ℕ) (xs : Sample k → List (Row s (d+1))) : Prop where
  exactList : Recorded rs xs
  ready : ∀ σ, r.P.Ready k σ (Row.label r.o.normal r.fallback) r.test (xs σ)
  fits : 2^d ≤ 2^k/32
  positive : 0 < 2^k-1

variable {r} (a : r.Starts rs xs)
include a

theorem Starts.even (σ : Sample k) : Even (xs σ).length :=
  (r.before_pass (k:=k) a.exactList.roots (a.exactList.size σ)).1

theorem Starts.continue : Recorded (rs.drop (2^d)) (fun σ => r.forward d k rs (xs σ) σ) :=
  r.recorded a.positive a.exactList

theorem Starts.value (e : Level.Alphabet s.live.a) (h : r.p.Consistent r.o)
    (f : List (Row.Token s.next) → ℝ) :
    avg (fun σ => r.price d k rs ((xs σ).map Row.token) f) / (2:ℝ)^k =
      avg (r.p.delta d r.o r.P k) +
      avg (fun σ => f ((r.forward d k rs (xs σ) σ).map Row.token)) / (2:ℝ)^k := by
  let _ := marksFinite s e
  have b := r.project a.positive a.exactList (fun _ ms => f (ms.map r.p.nextToken))
  dsimp only at b
  simp only [price_eq,avg_add,add_div,← b]
  refine congrArg₂ (· + ·) ?_ ?_
  · have t (σ : Sample k) :
        ((r.pairs d k (xs σ)).map (r.p.rate d)).sum / (2:ℝ)^k =
        r.p.delta d r.o r.P k σ := by
      rw [pairs,Plan.total_eq (a.ready σ)]
      exact r.p.rate_sum d r.o (a.ready σ) (a.even σ) h
    rw [← funext t]
    simp only [Inventory.avg,div_eq_mul_inv,← Finset.sum_mul]
    ring
  · simp only [Task.marks,forward,result,List.map_map,Function.comp_def,token_output]
    rfl
end Rule
end
end HeapBounds.Upper.Wake

#print axioms HeapBounds.Upper.Wake.Rule.Starts.value
