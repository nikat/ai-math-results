import HeapBounds.NavMerge

/-! Subtract the navigation potential at a block. The corrected
conditional price then splits exactly as a sum over the two children. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest
namespace Layout
variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}
variable {e : IsEmpty a.Pending} {d : l.Driver}


def debit (k r : ℕ) := iter k (Nav.total (k-5)) r []

theorem split_debit (k r : ℕ) (hk : 5 ≤ k) :
    debit (k+1) r = iter (k+1) (Nav.fee (2^(k+1)-1)) r [] + 2 * debit k (r+1) := by
  have t : Nav.total (k+1-5) = fun w => Nav.fee (2^(k+1)-1) w +
      (route (2^(k+1)-1) (Nav.total (k-5)) w + route (2^(k+1)-1) (Nav.total (k-5)) w) := by
    rw [show k+1-5 = k-5+1 by omega,Nav.total,show k-5+6 = k+1 by omega]
    simp only [two_mul]
  unfold debit
  rw [t,Nav.iter_add,Nav.iter_add,Nav.advance,two_mul]

def corrected (a : Level n v h p) (e : IsEmpty a.Pending) (k r : ℕ) (s : a.S) :=
  iter k (Nav.price a e s) r [] - debit k r

theorem Sound.merge_shift (hd : l.Sound e d) (t : Target) (c : Ctx) (x : ℕ)
    (b g : l.Group) (w : (l.next e).Group → Prog) (z : ℝ)
    (k r : ℕ) (hk : 5 ≤ k) (hn : 1 < n) (nk : n = 2^(k+1)-1)
    (ok : (l.next e).onGroup t c w
      (fun u => z + corrected (a.upper e) (noneAbove e) (k+1) r u)) :
    t.Paid (c.plug (Forest.insert x (.pair (l.full b) (l.full g))))
      (l.merge e d x b g w)
      (z + (corrected a e k (r+1) (l.mark b.2) + corrected a e k (r+1) (l.mark g.2))) := by
  refine (hd.merge_cost t c x b g w (z - debit (k+1) r) k r hn nk ?_).change ?_
  · intro i
    exact (ok i).change (by unfold corrected; ring)
  · unfold corrected
    rw [split_debit k r hk,← show Nav.fee n = Nav.fee (2^(k+1)-1) by rw [nk]]
    ring

#print axioms Sound.merge_shift
end Layout

end
end HeapBounds.Upper
