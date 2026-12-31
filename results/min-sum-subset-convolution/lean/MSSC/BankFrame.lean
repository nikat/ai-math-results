import MSSC.BankCall

/-! In dimension at least three even the first minimum lies above
the register area. Hence the tensor call preserves the scaled data. -/
namespace MSSC.RAM.Flow.BankK
open Kron RingK FoldK

variable {H W x V n u : Nat} {m t v : Mem}
open Covering

variable {β k q last : Nat} {ρ : Roles} {f g h : Table n}

theorem Outside.prepared (frame : Outside x last m v) (pos : 3 ≤ n)
    (lo : 135*2^n ≤ x-7) (rd : AxisK.Prepared β k q f g h ρ m) :
    AxisK.Prepared β k q f g h ρ v := by
  have two : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) pos
  have same (j : Nat) (hj : kept j ∧ j < 135*2^n) := frame j hj.1 (.inl (by omega))
  unfold kept at same
  have eq : AxisK.minima n v = AxisK.minima n m := by
    funext i
    exact same (recordAddr n i.val) (by unfold recordAddr; have := i.isLt; omega)
  have curr : Refine.Current β k f g v := by
    refine ⟨rd.scaled.arrays.frame ?_, (same 8 (by omega)).trans rd.scaled.left,
      (same 9 (by omega)).trans rd.scaled.level, ?_⟩
    · intro i hi
      unfold Copy.Protected Pack.base at hi
      exact same i (by omega)
    · change Convolution _ _ (AxisK.minima n v)
      rw [eq]
      exact rd.scaled.minima
  have start : Scale.start n = 130*2^n := by unfold Scale.start Pack.base; omega
  refine ⟨⟨curr,?_,?_⟩,eq.trans rd.height,
    ⟨(same _ (by omega)).trans rd.head.x,(same _ (by omega)).trans rd.head.y,
      (same _ (by omega)).trans rd.head.z,(same _ (by omega)).trans rd.head.bits⟩,
    ⟨fun i => (same _ (by omega)).trans (rd.vals.left i),
      fun i => (same _ (by omega)).trans (rd.vals.right i),
      fun i => (same _ (by omega)).trans (rd.vals.target i)⟩⟩
  · intro i
    exact (same _ (by have := i.isLt; omega)).trans (rd.scaled.lword i)
  · intro i
    exact (same _ (by have := i.isLt; omega)).trans (rd.scaled.rword i)

end MSSC.RAM.Flow.BankK
