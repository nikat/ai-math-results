import HeapBounds.SortingBatch

/-! Only the outcomes strictly before the current slot enter its
conditioning event. The list may be shorter than the slot number,
in which case both charges are zero. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option Elab.async false

open Truncation Forest
variable {ι α β : Type}



theorem Flow.image {γ : Type} [Fintype γ] {n : ℕ} (a : Flow α β)
    (hn : 0 < n) (lab : a.before.keys.Perm (List.range n)) (g : α → γ) (f : γ → ℝ) :
    ∑ σ ∈ ranks n a.before, f (g (a.label (value σ))) =
      (ranks n a.before).card * a.law.eval (fun x => f (g x)) := by
  let b : Flow γ β := {
    before := a.before
    after := a.after
    mark z := g (a.mark z)
    code := a.code
    law := a.law.map g
    fee := a.fee
    path := a.path
    ok t w p := a.ok t w (fun x => p (g x)) }
  exact b.average hn lab f

namespace Task
variable (a : Task ι α β)

def charge (l : List α) (j : ℕ) (f : α → ℝ) := (l[j]?.map f).getD 0

def quote (is : List ι) (j : ℕ) (f : α → ℝ) :=
  (is[j]?.map (fun x => (a.law x).eval f)).getD 0

def Earlier (j : ℕ) (E : List α → Bool) :=
  ∀ x y : List α, (∀ i < j, x[i]? = y[i]?) → E x = E y

theorem expected (is : List ι) (j : ℕ) (f : α → ℝ) (E : List α → Bool)
    (h : Earlier j E) :
    (a.product is).eval (fun x => if E x then charge x j f else 0) =
      (a.product is).eval (fun x => if E x then a.quote is j f else 0) := by
  induction is generalizing E j with
  | nil => simp [product,Dist.point,charge,quote]
  | cons i is ih =>
    cases j with
    | zero =>
      have z (y : List α) := h y [] (fun _ hi => by omega)
      simp only [z]
      cases E [] <;> simp [product,Dist.bind,Dist.map,charge,quote,Dist.const]
    | succ j =>
      simp only [product,Dist.bind,Dist.map,charge,quote,List.getElem?_cons_succ]
      apply congrArg (a.law i).eval
      funext i₀
      exact ih j (fun t => E (i₀::t)) (fun x y e =>
        h _ _ (by
          intro l hl
          cases l with
          | zero => rfl
          | succ m => exact e m (by omega)))

end Task
end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Task.expected
