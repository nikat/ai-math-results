import HeapBounds.SortingProbe
import HeapBounds.PhysicalRows

/-! Several disjoint operations are performed in their slot order.
The unwritten parts of the forest remain in the ambient context. -/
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


structure Task (ι α β : Type) where
  before : ι → Forest
  after : β → Forest
  mark : β → α
  code : ι → Chain β
  law : ι → Concrete.Dist α
  fee : ι → ℝ
  path : ∀ i v, Path v (code i)
  ok : ∀ i (t : Target) (c : Ctx) (w : β → Prog) (f : α → ℝ),
    (∀ z, t.Paid (c.plug (after z)) (w z) (f (mark z))) →
      t.Paid (c.plug (before i)) (code i w) (fee i + (law i).eval f)

namespace Task
variable (a : Task ι α β)

def program : List ι → Chain (List β)
  | [],w => w []
  | i::is,w => a.code i (fun z => program is (fun l => w (z::l)))

def product : List ι → Concrete.Dist (List α)
  | [] => Dist.point []
  | i::is => (a.law i).bind (fun y => (product is).map (y :: ·))

def prior (is : List ι) := pack (is.map a.before)
def posterior (zs : List β) := pack (zs.map a.after)
def price (is : List ι) := (is.map a.fee).sum

theorem program_path (is : List ι) (v : Val) : Path v (a.program is) := by
  induction is with
  | nil => exact Path.stop v []
  | cons i is ih =>
    refine (a.path i v).bind (X:=fun z w => a.program is (fun l => w (z::l))) ?_
    intro z
    exact ih.bind (X:=fun l w => w (z::l)) (fun _ => Path.stop _ _)

theorem correct (is : List ι) (t : Target) (c : Ctx) (w : List β → Prog)
    (f : List α → ℝ)
    (hw : ∀ zs, t.Paid (c.plug (a.posterior zs)) (w zs) (f (zs.map a.mark))) :
    t.Paid (c.plug (a.prior is)) (a.program is w) (a.price is + (a.product is).eval f) := by
  induction is generalizing c w f with
  | nil => exact (hw []).change (zero_add _).symm
  | cons i is ih =>
    have e := a.ok i t (c.fst (a.prior is)) (fun z => a.program is (fun l => w (z::l)))
      (fun x => a.price is + (a.product is).eval (fun y => f (x::y))) (fun z =>
        ih (c.snd (a.after z)) (fun l => w (z::l)) (fun l => f (a.mark z::l))
          (fun l => hw (z::l)))
    apply e.change
    rw [Dist.add,Dist.const,← add_assoc]
    simp only [price,List.map_cons,List.sum_cons,product,Dist.bind,Dist.map]

def batch (c : Ctx) (is : List ι) : Flow (List α) (List β) where
  before := c.plug (a.prior is)
  after zs := c.plug (a.posterior zs)
  mark zs := zs.map a.mark
  code := a.program is
  law := a.product is
  fee := a.price is
  path := a.program_path is
  ok t w f hw := a.correct is t c w f hw

end Task

end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Task.batch
