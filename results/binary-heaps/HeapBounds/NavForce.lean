import HeapBounds.NavParcel

/-! Run a list of deferred jobs in their ambient context and finish
the entire tree, including every unvisited block. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

namespace Parcel
variable {s : Shelf} {d : ℕ}

def execute : List (Parcel s d) → (List s.Entry → Prog) → Prog
  | [], w => w []
  | p::ps,w => p.run fun g => execute ps (fun gs => w (g::gs))

theorem execute_paid (ps : List (Parcel s d)) (t : Target) (c : Ctx)
    (w : List s.Entry → Prog) (z : ℝ)
    (hw : ∀ gs, gs.length = ps.length →
      t.Paid (c.plug (stack (gs.map s.forest))) (w gs) (z + (gs.map (s.price d)).sum)) :
    t.Paid (c.plug (stack (ps.map before))) (execute ps w) (z + (ps.map cost).sum) := by
  induction ps generalizing c w z with
  | nil => exact hw [] rfl
  | cons p ps ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,add_comm p.cost,← add_assoc]
    refine p.paid t (c.fst (stack (ps.map before))) _ _ ?_
    intro g
    rw [add_right_comm]
    refine ih (c.snd (s.forest g)) (fun gs => w (g::gs)) (z + s.price d g) ?_
    intro gs hgs
    apply (hw (g::gs) (congrArg Nat.succ hgs)).change
    rw [List.map_cons,List.sum_cons,add_assoc]

theorem finish (xs : List ℕ) (ps : List (Parcel s d))
    (hx : xs.length = 2^d-1) (hp : ps.length = 2^d) :
    ∃ p, (target (s.live.k+d+1) (2^(s.live.k+d+1)-1)).Paid
      (.pair (stack (xs.map single)) (stack (ps.map before))) p
      (fixed (s.live.k+d)*2^(s.live.k+d+1) + (ps.map cost).sum) := by
  let w (gs : List s.Entry) : Prog :=
    if hg : gs.length = 2^d then (s.conclude d xs gs hx hg).choose else .pure .nil
  refine ⟨execute ps w,execute_paid ps _ (.snd .hole (stack (xs.map single))) w _ ?_⟩
  intro gs h
  rw [show w gs = (s.conclude d xs gs hx (h.trans hp)).choose by
    unfold w; rw [dite_eq_left (h.trans hp)]]
  exact (s.conclude d xs gs hx (h.trans hp)).choose_spec

#print axioms finish
end Parcel
end
end HeapBounds.Upper
