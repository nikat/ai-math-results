import HeapBounds.SortingRegroup

/-! The precondition of the 63-key program agrees exactly with
the labelled 31-key frontier, including its unused free labels. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Truncation.Concrete Truncation.Concrete.Boundary Upper Upper.Realization
open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Sorting.Parents.Tickets
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

variable {k : ℕ}


variable [LinearOrder State] (s : Sample k)

def background63 (k : ℕ) := Ctx.snd .hole (pack (rem63 k))
def batch63 := pass63.batch (background63 k) (jobs63 s)

theorem compatible63 (hk : 6 ≤ k) :
    Same (batch63 s).before (frontier s) := by
  let g := jobs63 s
  have h : Same (pass63.prior g) (pair (pack (g.map free63)) (pack (rows s))) := by
    have eq := (pack_zip leftPacked rightPacked g).trans
      ((pack_append _ _).symm.trans (pack_perm (rows_perm s hk)))
    exact (pack_zip free63 (fun x => pair (leftPacked x) (rightPacked x)) g).trans
      ((Same.refl _).together eq)
  have c := ((Same.refl (pack (rem63 k))).together h).trans (assoc _ _ _).symm
  have a := c.trans (((pack_append _ _).symm.together (Same.refl _)).trans
    (pack_append _ _).symm)
  unfold g at a
  rw [residual_eq s hk] at a
  exact a

theorem rank_set63 (hk : 6 ≤ k) :
    ranks (2^k-1) (batch63 s).before = ranks (2^k-1) (frontier s) := by
  ext σ
  rw [Forest.mem,Forest.mem,(compatible63 s hk).iff]

theorem local63 (hk : 6 ≤ k)
    (lab : (frontier s).keys.Perm (List.range (2^k-1)))
    (f : layer5.S → ℝ) (j : ℕ) (E : List layer5.S → Bool) (he : Upper.Task.Earlier j E) :
    (∑ σ ∈ ranks (2^k-1) (frontier s),
      if E (pass63.marks (jobs63 s) (value σ))
      then Upper.Task.charge (pass63.marks (jobs63 s) (value σ)) j f else 0) =
    ∑ σ ∈ ranks (2^k-1) (frontier s),
      if E (pass63.marks (jobs63 s) (value σ)) then pass63.quote (jobs63 s) j f else 0 := by
  let _ : Fintype layer5.S := Routed.states
  rw [← rank_set63 s hk]
  have pos : 0 < 2^k-1 := by
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    norm_num at a
    omega
  exact pass63.conditional _ _ pos ((compatible63 s hk).perm.trans lab) j f E he


end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.local63
