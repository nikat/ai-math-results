import DualColoring.RootRAM
import DualColoring.SlotMatrix
import DualColoring.ReadSlot

/-!
# From the residual adjacency matrix to a top coefficient
-/

namespace DualColoring.RAM
open Lean.Grind

def residualCost (N t q : Nat) :=
  N * (200 * (N+1)^6) + (N * vertexCost N t q + N * (8 * (t+1)^2 * 2^t))

namespace Family
variable {Ω F : Type} [Field F] {N t : Nat} (D : Family Ω F N t) {A : Mem Ω F}

theorem fromMatrix
    (adj : ∀ i < N, ∀ j < N, A.Has (fun w => bit ((D.G w).adj i j)))
    (tags : ∀ i < N, ∀ j < N, A.Has (fun w => D.f w (i,j))) :
    Build A (residualCost N t D.values.length) (fun B => B.Has D.output) := by
  have vtx (v : Fin N) : Build A (200 * (N+1)^6) (fun B => D.Ready B v) := by
    rw [show 200 * (N+1)^6 = 100 * (N+1)^6 + 100 * (N+1)^6 by omega]
    refine (slotMatrix D.ct v.isLt D.rank D.degree adj).bind fun B e slots => ?_
    have prepared := readSlots D.ct (D.slots v) D.f D.a v.isLt D.rank
      (fun i hi j hj => (adj i hi j hj).mono e) (fun i hi j hj => (tags i hi j hj).mono e)
      slots (fun w i hi => slot_active_iff (D.G w) v.isLt D.rank (D.degree w v v.isLt) i hi)
    exact prepared.map fun C _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  have prep := Build.batch (List.finRange N) (200 * (N+1)^6)
    (fun v B => D.Ready B v) (fun _ {_ _} e h => h.mono e) (fun v _ => vtx v)
  rw [List.length_finRange] at prep
  exact prep.bind fun _ _ h => D.search fun v => h v (List.mem_finRange v)

end Family
end DualColoring.RAM
