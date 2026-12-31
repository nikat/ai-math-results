import MSSC.PackLiveLoopStep
import MSSC.PackSortFixed

/-! Save both addresses in registers before overwriting the live flags.
The input expressions may inspect the old destination table. -/
namespace MSSC.Edition2.Stages
open RAM RAM.Flow

variable {I : Type} {S : Scope I} {dst src C : I → Nat} {f : ∀ i, Fin (C i) → Bool}

private theorem copy_fixed (addr : Sort.Fixed S dst) (start : Sort.Fixed S src)
    (cnt : Reads S C) (safe : ∀ i, dst i + C i ≤ src i)
    (room : ∀ i, src i + C i ≤ S.h i)
    (stored : ∀ i, Stored (S.data i) (src i) (C i) (f i)) :
    Write S (fun i => region (S.data i) (dst i) (C i)
      (fun j => S.data i (src i+j))) C := by
  let value := fun i j => S.data i (src i+j)
  let d := block S dst value
  let D := S.within C d
  have ptr : Reads D (fun j => src j.1+j.2.val) :=
    (start.within C d).get.add (Read.at_index cnt d)
  have bound (j : Cursor C) : src j.1+j.2.val < D.h j :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2.isLt _) (room _)
  have flag (j : Cursor C) : D.data j (src j.1+j.2.val) = if f j.1 j.2 then 1 else 0 := by
    refine Eq.trans ?_ (stored _ _)
    have := safe j.1
    exact ite_eq_right (by omega)
  have input := load_flag (flag:=fun j => f j.1 j.2) ptr bound flag
  exact Write.fill (base:=dst) (f:=value) cnt (addr.within C d).get
    (input.congr (fun j => (stored _ _).symm))
    (fun i => Nat.le_trans (safe i) (Nat.le_trans (Nat.le_add_right ..) (room i)))

theorem copy (addr : Reads S dst) (start : Reads S src) (cnt : Reads S C)
    (safe : ∀ i, dst i + C i ≤ src i) (room : ∀ i, src i + C i ≤ S.h i)
    (stored : ∀ i, Stored (S.data i) (src i) (C i) (f i)) :
    ∃ out, Write S out C ∧ (∀ i, Stored (out i) (dst i) (C i) (f i)) ∧
      (∀ i j, j < dst i ∨ dst i+C i ≤ j → out i j = S.data i j) := by
  let a := fun i => (↑(dst i) : Int)
  let b := fun i => (↑(src i) : Int)
  have body := copy_fixed ((Sort.freeze addr).bind b) (Sort.freeze (start.bind a))
    ((cnt.bind a).bind b) safe room stored
  refine ⟨_,Sort.borrow addr (Sort.borrow (start.bind a) body),?_,?_⟩
  · intro i j
    exact (region_at _ _ _ j.isLt).trans (stored i j)
  · intro i j hj
    exact ite_eq_right (by omega)

end MSSC.Edition2.Stages
