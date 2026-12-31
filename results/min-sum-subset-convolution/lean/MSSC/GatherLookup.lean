import MSSC.GatherState
import MSSC.GatherValue

/-! One signed difference and target tag, or one value and right tag.
The same routine applies to arbitrary signed input tables. -/
namespace MSSC.RAM.Flow.GatherK
open Covering.Join

variable {n B k H W Q a b c x y z r N L : Nat} {m t : Mem}
  {X Y Z : Table n} {g : Index n} {side : Bool} {xs ys : List (Label n)}

def lookup (side : Bool) := if side then left else right

def lookupCost (side : Bool) := if side then 6 else 3

theorem lookup_eval (side : Bool) (i : Label n) (h : Tables m H W x y z g X Y Z)
    (zero : m 2 = 0) (one : m 3 = 1) (fst : m 13 = i.1.val) (snd : m 14 = i.2.val)
    (hx : ∀ i, (X i).natAbs ≤ 2^B) (hy : ∀ i, (Y i).natAbs ≤ 2^B)
    (hz : ∀ i, (Z i).natAbs ≤ 2^B) (bits : n+B+4 ≤ W) :
    ∃ t, Eval H W (lookup side) m t (lookupCost side) ∧
      t 15 = (record side g X Y Z i).2.1 ∧ t 16 = (record side g X Y Z i).2.2 ∧
      Data W ((record side g X Y Z i).2.1) ∧ Data W ((record side g X Y Z i).2.2) ∧
      (∀ j, j ≠ 15 → j ≠ 16 → j ≠ 17 → t j = m j) := by
  have reg := h.dx.down (j:=46) (by have := h.lx; omega)
  have fit (v : Int) (hv : v.natAbs ≤ 2^B) : Data W v :=
    Nat.le_trans (Kron.width_of_pow hv) (by omega)
  have tag (v : Int) (hv : v.natAbs ≤ 2^n) : Data W v :=
    Nat.le_trans (Kron.width_of_pow hv) (by omega)
  cases side
  · have small := tag (-(i.1.val : Int)) (by omega)
    have val := fit _ (hy i.1)
    obtain ⟨t,ev,out,p,save⟩ := right_eval fst h.right zero (h.Yat i.1) reg h.ly
      (h.dy.down (by omega)) val small
    exact ⟨_,ev,out,p,val,small,save⟩
  · have small := tag ((i.2.val : Int)+1) (by omega)
    have val : Data W (Z i.2-X i.1) := by
      have le := Int.natAbs_sub_le (Z i.2) (X i.1)
      have sum := Nat.le_trans le (Nat.add_le_add (hz i.2) (hx i.1))
      rw [←Nat.mul_two,←Nat.pow_succ] at sum
      exact Nat.le_trans (Kron.width_of_pow sum) (by omega)
    obtain ⟨t,ev,out,p,save⟩ := left_eval fst snd h.left h.target one (h.Xat i.1) (h.Zat i.2)
      reg h.lx h.lz (h.dx.down (by omega)) (h.dz.down (by omega))
      (fit _ (hx i.1)) (fit _ (hz i.2)) val small
    have eq : (record true g X Y Z i).2.2 = (i.2.val : Int)+1 := Int.add_comm ..
    exact ⟨_,ev,out,p.trans eq.symm,val,by rw [eq]; exact small,save⟩

end MSSC.RAM.Flow.GatherK
