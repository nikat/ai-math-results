import HeapBounds.SortingConditional

/-! The list of all marks has the full product law. The continuation only has to work at the realized length. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 12000
set_option Elab.async false

variable {α β ι : Type} {n : ℕ}

namespace Task
variable (a : Task ι α β)

theorem correct_length (is : List ι) (t : Target) (c : Ctx) (w : List β → Prog)
    (f : List α → ℝ)
    (hw : ∀ zs : List β, zs.length = is.length →
      t.Paid (c.plug (a.posterior zs)) (w zs) (f (zs.map a.mark))) :
    t.Paid (c.plug (a.prior is)) (a.program is w) (a.price is + (a.product is).eval f) := by
  induction is generalizing c w f with
  | nil => exact (hw [] rfl).change (zero_add _).symm
  | cons i is ih =>
    have e := a.ok i t (c.fst (a.prior is)) (fun z => a.program is (fun l => w (z::l)))
      (fun x => a.price is + (a.product is).eval (fun y => f (x::y))) (fun z =>
        ih (c.snd (a.after z)) (fun l => w (z::l)) (fun l => f (a.mark z::l))
          (fun l hl => hw (z::l) (congrArg Nat.succ hl)))
    apply e.change
    rw [Dist.add,Dist.const,← add_assoc]
    simp only [price,List.map_cons,List.sum_cons,product,Dist.bind,Dist.map]

theorem product_eq (is : List ι) (f g : List α → ℝ) (h : ∀ xs, xs.length = is.length → f xs = g xs) :
    (a.product is).eval f = (a.product is).eval g := by
  induction is generalizing f g with
  | nil => exact h [] rfl
  | cons i is ih =>
    apply congrArg (a.law i).eval
    funext x
    exact ih (fun l => f (x::l)) (fun l => g (x::l))
      (fun l hl => h _ (congrArg Nat.succ hl))

theorem price_law [Fintype α] (c : Ctx) (is : List ι) (hn : 0 < n)
    (lab : (c.plug (a.prior is)).keys.Perm (List.range n)) (f : List α → ℝ) :
    ∑ σ ∈ ranks n (c.plug (a.prior is)), f (a.marks is (value σ)) =
      (ranks n (c.plug (a.prior is))).card * (a.product is).eval f := by
  let tag (xs : List α) (i : Fin is.length) := xs[i.val]?
  let g (v : Fin is.length → Option α) : ℝ :=
    if h : ∃ xs, xs.length = is.length ∧ tag xs = v then f h.choose else 0
  have e (xs) (hx : xs.length = is.length) : g (tag xs) = f xs := by
    have h : ∃ ys, ys.length = is.length ∧ tag ys = tag xs := ⟨xs,hx,rfl⟩
    rw [show g (tag xs) = f h.choose by simp only [g,dite_eq_left h]]
    apply congrArg f
    apply List.ext_getElem?
    intro i
    by_cases hi : i < is.length
    · exact congrFun h.choose_spec.2 ⟨i,hi⟩
    · rw [List.getElem?_eq_none (by rw [h.choose_spec.1]; omega),
        List.getElem?_eq_none (by rw [hx]; omega)]
  have u := (a.batch c is).image hn lab tag g
  simp only [a.batch_label] at u
  refine (sum_congr rfl ?_).trans (u.trans (congrArg (_ * ·) (a.product_eq _ _ _ e)))
  intro σ _
  exact (e _ (by simp [marks])).symm
end Task

end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Task.price_law
