import HeapBounds.PhysicalRows
import HeapBounds.NavStack

namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option Elab.async false


namespace Forest
variable {a b c d : Forest}

theorem Same.together (h : Same a b) (k : Same c d) :
    Same (.pair a c) (.pair b d) :=
  (h.lift (.fst .hole c)).trans (k.lift (.snd .hole b))

theorem pack_append (p q : List Forest) :
    Same (pack (p ++ q)) (.pair (pack p) (pack q)) := by
  induction p with
  | nil => exact (left_empty _).symm
  | cons a p ih =>
    exact ((Same.refl a).together ih).trans (assoc _ _ _).symm

theorem pack_perm {p q : List Forest} (h : p.Perm q) :
    Same (pack p) (pack q) := by
  refine ⟨?_,?_⟩
  · rw [pack_keys,pack_keys]; exact h.flatMap (fun _ _ => .refl _)
  · intro v
    rw [pack_holds,pack_holds]
    simp only [h.mem_iff]

theorem pack_zip {ι : Type} (u v : ι → Forest) (p : List ι) :
    Same (pack (p.map (fun i => pair (u i) (v i))))
      (.pair (pack (p.map u)) (pack (p.map v))) := by
  induction p with
  | nil => exact (left_empty _).symm
  | cons a p ih =>
    exact ((Same.refl _).together ih).trans (interchange _ _ _ _)

end Forest

end
end HeapBounds.Upper
