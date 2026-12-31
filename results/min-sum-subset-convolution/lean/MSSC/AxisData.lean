import MSSC.AxisRead
import MSSC.KronWidth

/-! Bit bounds for all intermediate values in an axis step. The frame
extends through both scaled tables and the current prefix minima. -/
namespace MSSC.RAM.Flow.AxisK
open Covering

variable {n β k W : Nat} {f g : Table n} {m t : Mem}

theorem offset_bound {l : Nat} (β : Nat) (hl : l ≤ 2^n) :
    (offset β l).natAbs ≤ 2^(n+β+5) := by
  rw [offset,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
    show n+β+5 = β+5+n by omega,Nat.pow_add 2 (β+5) n]
  exact Nat.mul_le_mul_left _ hl

theorem data (scaled : Scale.Scaled β k f g m) (hk : k ≤ β) (bits : n+β+12 ≤ W)
    (j : Tint) (rev : Bool) (l : Nat) (hl : l < 2^n) :
    let v := m (pointer n j rev l)
    Data W v ∧ Data W (v / divisor j) ∧ Data W (v / divisor j * sign j rev) ∧
      Data W (v / divisor j * sign j rev + offset β l) ∧ Data W (offset β (l+1)) := by
  let v := m (pointer n j rev l)
  obtain ⟨_,raw,div⟩ := read_axis scaled hk j rev ⟨l,hl⟩
  have signed : (v / divisor j * sign j rev).natAbs ≤ 2^(β+2) := by
    have unit : (sign j rev).natAbs = 1 := by unfold sign; split <;> rfl
    rw [Int.natAbs_mul,unit,Nat.mul_one]
    exact div
  have small {z : Int} (h : z.natAbs ≤ 2^(β+2)) : Data W z :=
    Nat.le_trans (Kron.width_of_pow h) (by omega)
  refine ⟨small raw,small div,small signed,?_,?_⟩
  · have pad := Nat.le_trans signed (Nat.pow_le_pow_right (by decide)
      (by omega : β+2 ≤ n+β+5))
    have bound := Nat.le_trans (Int.natAbs_add_le ..)
      (Nat.add_le_add pad (offset_bound β (Nat.le_of_lt hl)))
    rw [←Nat.mul_two,←Nat.pow_succ] at bound
    exact Nat.le_trans (Kron.width_of_pow bound) (by omega)
  · exact Nat.le_trans (Kron.width_of_pow (offset_bound (l:=l+1) β hl)) (by omega)

theorem scaled_frame (scaled : Scale.Scaled β k f g m)
    (save : ∀ i, i < 2 ∨ i = 8 ∨ i = 9 ∨ 64 ≤ i ∧ i < 132*2^n → t i = m i) :
    Scale.Scaled β k f g t ∧ minima n t = minima n m := by
  have pos := Nat.two_pow_pos n
  have start : Scale.start n = 130*2^n := by unfold Scale.start Pack.base; omega
  refine ⟨⟨Scale.preserve scaled.toCurrent ?_,?_,?_⟩,?_⟩
  · intro i hi
    exact save _ (by omega)
  · intro i
    have := i.isLt
    exact (save _ (by omega)).trans (scaled.lword i)
  · intro i
    have := i.isLt
    exact (save _ (by omega)).trans (scaled.rword i)
  · funext i
    have := i.isLt
    exact save (recordAddr n i.val) (by unfold recordAddr; omega)

end MSSC.RAM.Flow.AxisK
