import HeapBounds.SortingFlow

/-! The real mark law follows by testing the same computation with
two terminal programs. One stops immediately and one performs a
single known comparison on a given event. These testing programs
do not occur in the heap construction. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option Elab.async false


open Truncation Forest Inventory.Lower.Sorting

namespace Flow
variable {α β γ δ : Type}


def acceptAll (n : ℕ) : Target := ⟨n,fun _ _ => True⟩

def flag (b : Bool) : Prog :=
  if b then .cmp 0 0 (.pure .nil) (.pure .nil) else .pure .nil

theorem flag_cost (v : Val) (b : Bool) : ((flag b).cost v : ℝ) = if b then 1 else 0 := by
  cases b <;> simp [flag,Prog.cost]

theorem flag_ok {n : ℕ} (hn : 0 < n) (s : Forest) (b : Bool) :
    (acceptAll n).Paid s (flag b) (if b then 1 else 0) := by
  intro _
  constructor
  · intro σ _
    refine ⟨trivial,?_⟩
    cases b <;> simp [flag,Prog.Uses,acceptAll,hn]
  · simp only [Target.cost,flag_cost,sum_const,nsmul_eq_mul]

variable {n : ℕ} (a : Flow α β)
    (hn : 0 < n) (lab : a.before.keys.Perm (List.range n))
include lab

theorem cost_sum :
    ∑ σ ∈ ranks n a.before, ((a.path (value σ)).length:ℝ) =
      (ranks n a.before).card * a.fee := by
  have h := (a.ok (acceptAll n) (fun _ => .pure .nil) (fun _ => 0)
    (fun _ => Target.Paid.pure (fun _ _ _ => trivial)) lab).2
  change (∑ σ ∈ ranks n a.before, ((a.code _).cost (value σ):ℝ)) = _ at h
  simp only [Path.cost (a.path _),Prog.cost,add_zero,Dist.const] at h
  exact h

include hn

theorem probability (f : α → Bool) :
    ∑ σ ∈ ranks n a.before, Dist.indicator f (a.label (value σ)) =
      (ranks n a.before).card * a.law.probability f := by
  have h := (a.ok (acceptAll n) (fun i => flag (f (a.mark i))) (Dist.indicator f)
    (fun i => flag_ok hn _ (f (a.mark i))) lab).2
  change (∑ σ ∈ ranks n a.before, ((a.code _).cost (value σ):ℝ)) = _ at h
  simp only [Path.cost (a.path _),Nat.cast_add,flag_cost,sum_add_distrib,a.cost_sum lab,mul_add] at h
  exact add_left_cancel h

theorem average [Fintype α] (f : α → ℝ) :
    ∑ σ ∈ ranks n a.before, f (a.label (value σ)) = (ranks n a.before).card * a.law.eval f := by
  let g (i : α) (x : α) := decide (x = i)
  have z (i x) : Dist.indicator (g i) x = point i x := by simp [Dist.indicator,g,point]
  have h (i : α) := a.probability hn lab (g i)
  simp only [Dist.probability,z,funext (z _)] at h
  rw [← weights a.law f,mul_sum]
  simp_rw [mul_left_comm ((ranks n a.before).card : ℝ)]
  simp only [← h,mul_sum]
  rw [sum_comm (s:=univ)]
  exact sum_congr rfl fun _ _ => by simp [point]

end Flow

end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Flow.average
