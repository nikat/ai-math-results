import HeapBounds.NavDispatch

/-! Passing an additive charge from one batch to the next. The
charge on the physical output is kept separate from the mark,
whose law has a finite alphabet. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


namespace Task
variable {ι α β : Type} (a : Task ι α β)
    (input : ι → ℝ) (output : β → ℝ)

def Weighted := ∀ i (t : Target) (c : Ctx) (w : β → Prog) (f : α → ℝ),
    (∀ z, t.Paid (c.plug (a.after z)) (w z) (output z + f (a.mark z))) →
      t.Paid (c.plug (a.before i)) (a.code i w) (input i + (a.law i).eval f)

variable {a input output}

theorem Weighted.list (h : a.Weighted input output) (is : List ι) (t : Target)
    (c : Ctx) (w : List β → Prog) (f : List α → ℝ)
    (hw : ∀ zs, zs.length = is.length → t.Paid (c.plug (a.posterior zs))
      (w zs) ((zs.map output).sum + f (zs.map a.mark))) :
    t.Paid (c.plug (a.prior is)) (a.program is w)
      ((is.map input).sum + (a.product is).eval f) := by
  induction is generalizing c w f with
  | nil => exact hw [] rfl
  | cons i is ih =>
    have e := h i t (c.fst (a.prior is)) (fun z => a.program is (fun l => w (z::l)))
      (fun x => (is.map input).sum + (a.product is).eval (fun y => f (x::y))) (by
        intro z
        rw [← add_assoc, add_comm (output z)]
        have r := ih (c.snd (a.after z)) (fun l => w (z::l))
          (fun l => output z + f (a.mark z::l)) (by
            intro l hl
            apply (hw (z::l) (congrArg Nat.succ hl)).change
            simp only [List.map_cons,List.sum_cons]
            rw [add_assoc,add_left_comm])
        rw [Dist.add,Dist.const,← add_assoc] at r
        exact r)
    apply e.change
    rw [Dist.add,Dist.const,← add_assoc]
    simp only [List.map_cons,List.sum_cons,product,Dist.bind,Dist.map]

#print axioms Weighted.list
end Task
end
end HeapBounds.Upper
