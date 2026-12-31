import MSSC.PackPassSelect
import MSSC.PackLiveLoop

/-! Compose temporary arrays with exact heap boundaries.  Each
extension can retain indexed reads of the earlier arrays. -/
namespace MSSC.Edition2.Dense.Pass
open RAM RAM.Flow

variable {I : Type} {S D : Scope I} {top len T U : I → Nat} {a b : I → Mem}

structure Mark (S : Scope I) (top T : I → Nat) (a : I → Mem) : Prop where
  cmd : Write (S.grow top) a T
  up : ∀ i, S.h i ≤ top i
  frame : ∀ i j, j < S.h i ∨ top i ≤ j → a i j = S.data i j

namespace Mark

def ctx (h : Mark S top T a) : Extends S ((S.grow top).update a) id :=
  ⟨id,fun _ _ => rfl,fun _ => rfl,h.up,fun i j hj => h.frame i j (.inl hj)⟩

def pick (e : Extends S D id) (k : I → Nat) :
    Extends (S.pick k) (D.pick k) id where
  var := Option.map e.var
  arg j t := by cases t with | none => rfl | some v => exact e.arg j.1 v
  size j := e.size j.1
  high j := e.high j.1
  data j := e.data j.1

theorem next (h : Mark S top T a) (z : Mark ((S.grow top).update a) len U b) :
    Mark S len (fun i => T i + U i) b := by
  have eq (i : I) : top i ≤ len i := z.up i
  refine ⟨(h.cmd.grow eq).seq z.cmd,fun i => Nat.le_trans (h.up i) (eq i),?_⟩
  intro i j hj
  exact (z.frame i j (hj.imp_left fun l => Nat.lt_of_lt_of_le l (h.up _))).trans
    (h.frame i j (hj.imp_right (Nat.le_trans (eq i))))

theorem restrict {C : I → Nat} (h : Mark (S.grow C) top T a) (low : ∀ i, S.h i ≤ C i) :
    Mark S top T a :=
  ⟨h.cmd,fun i => Nat.le_trans (low i) (h.up i),fun i j hj =>
    h.frame i j (hj.imp_left fun l => Nat.lt_of_lt_of_le l (low i))⟩

end Mark
end MSSC.Edition2.Dense.Pass
