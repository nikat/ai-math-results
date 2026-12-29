import HeapBounds.SortingWindow

/-! Slotwise conditional prices on the original input permutations,
derived from the price theorem for the entire finite batch. -/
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


namespace Task
variable (a : Task ι α β)


def outcome (v : Val) (i : ι) := (a.path i v).output

theorem program_get (is : List ι) (v : Val) (w : List β → Prog) :
    (a.program is w).run v = (w (is.map (a.outcome v))).run v := by
  induction is generalizing w with
  | nil => rfl
  | cons i is ih =>
    rw [program,(a.path i v).run]
    exact ih (fun zs => w (a.outcome v i :: zs))

theorem batch_get (c : Ctx) (is : List ι) (v : Val) :
    (a.batch c is).get v = is.map (a.outcome v) := by
  apply Flow.unique (v:=v)
  intro w
  exact (((a.batch c is).path v).run w).symm.trans (a.program_get is v w)

def marks (is : List ι) (v : Val) := (is.map (a.outcome v)).map a.mark

theorem batch_label (c : Ctx) (is : List ι) (v : Val) :
    (a.batch c is).label v = a.marks is v := by
  rw [Flow.label,a.batch_get]
  rfl

variable [Fintype α] {n : ℕ} (c : Ctx) (is : List ι)
    (hn : 0 < n) (lab : (c.plug (a.prior is)).keys.Perm (List.range n))
include hn lab

theorem conditional (j : ℕ) (f : α → ℝ) (E : List α → Bool)
    (h : Earlier j E) :
    ∑ σ ∈ ranks n (c.plug (a.prior is)),
        (if E (a.marks is (value σ)) then charge (a.marks is (value σ)) j f else 0) =
      ∑ σ ∈ ranks n (c.plug (a.prior is)),
        (if E (a.marks is (value σ)) then a.quote is j f else 0) := by
  let tag (x : List α) := (E x,x[j]?)
  let cost (z : Bool × Option α) : ℝ := if z.1 then (z.2.map f).getD 0 else 0
  let price (z : Bool × Option α) : ℝ := if z.1 then a.quote is j f else 0
  have u := (a.batch c is).image hn lab tag cost
  have v := (a.batch c is).image hn lab tag price
  simp only [a.batch_label] at u v
  exact u.trans ((congrArg (fun z => ((ranks n (a.batch c is).before).card:ℝ) * z)
    (a.expected is j f E h)).trans v.symm)

end Task
end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Task.conditional
