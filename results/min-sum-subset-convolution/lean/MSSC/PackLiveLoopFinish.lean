import MSSC.PackLiveLoopCopy
import MSSC.PackIncrementPrep

/-! A stage has prepared the next flags within its private workspace.
Run the last increment using the prepared data, then move the flags
to their permanent positions. Neither operation changes earlier input. -/
namespace MSSC.Edition2.Stages
open Dense Dense.Contraction RAM RAM.Flow

variable {I : Type} {S : Scope I} {dest L H C src top T U : I → Nat}
    {after : ∀ i, Fin (C i) → Bool} {f : I → Nat → Int} {mid : I → Mem}

theorem finish (area : Dense.Contraction.Array S dest L H) (cnt : Reads S C)
    (start : Reads S src) (addr : Reads S top)
    (safe : ∀ i, S.h i + C i ≤ src i) (inside : ∀ i, src i + C i ≤ top i)
    (le : ∀ i, top i ≤ dest i) (cmd : Write (S.grow top) mid T)
    (frame : ∀ i j, j < S.h i ∨ top i ≤ j → mid i j = S.data i j)
    (flags : ∀ i, Stored (mid i) (src i) (C i) (after i))
    (act : Increment ((S.grow top).update mid) dest L U f) :
    ∃ out, Write (S.grow H) out (fun i => T i + U i + C i) ∧
      Effect S dest L f out ∧ ∀ i, Stored (out i) (S.h i) (C i) (after i) := by
  have low (i : I) : S.h i + C i ≤ top i :=
    Nat.le_trans (safe i) (Nat.le_trans (Nat.le_add_right ..) (inside i))
  have small (i : I) : S.h i ≤ top i := Nat.le_trans (Nat.le_add_right ..) (low i)
  have high (i : I) : top i ≤ H i :=
    Nat.le_trans (le i) (Nat.le_trans (Nat.le_add_right ..) (area.room i))
  have prep := Increment.prepared area addr small le frame
  obtain ⟨sum,run,change,held⟩ := act.write prep
  have keep (i : I) (j : Nat) (hj : j < S.h i ∨ dest i + L i ≤ j) :
      sum i j = S.data i j := by
    rcases hj with lo|hi
    · exact (held i j (.inl (Nat.lt_of_lt_of_le lo (small i)))).trans (frame i j (.inl lo))
    · exact (held i j (.inr hi)).trans
        (frame i j (.inr (Nat.le_trans (le i) (Nat.le_trans (Nat.le_add_right ..) hi))))
  let D := (S.grow H).update sum
  let ext : Extends S D id :=
    ⟨id,fun _ _ => rfl,fun _ => rfl,fun i => Nat.le_trans (small i) (high i),
      fun i j hj => keep i j (.inl hj)⟩
  have stored (i : I) : Stored (D.data i) (src i) (C i) (after i) := by
    intro c
    have lt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.isLt _) (inside i)
    exact (held i _ (.inl lt)).trans (flags i c)
  obtain ⟨out,move,ready,away⟩ :=
    copy (area.start.grow ext) (start.grow ext) (cnt.grow ext) safe
      (fun i => Nat.le_trans (inside i) (high i)) stored
  refine ⟨out,((cmd.grow high).seq run).seq move,⟨?_,?_⟩,ready⟩
  · intro i j hj
    have topHere := Nat.le_trans (le i) (Nat.le_add_right (dest i) j)
    exact (away i _ (.inr (Nat.le_trans (low i) topHere))).trans
      ((change i j hj).trans (congrArg (·+f i j) (frame i _ (.inr topHere))))
  · intro i j hj
    have free := Nat.le_trans (low i) (Nat.le_trans (le i) (Nat.le_add_right (dest i) (L i)))
    exact (away i j (hj.imp_right (Nat.le_trans free))).trans (keep i j hj)

end MSSC.Edition2.Stages
