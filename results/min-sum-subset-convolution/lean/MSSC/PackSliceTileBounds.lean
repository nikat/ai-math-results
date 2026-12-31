import MSSC.PackSliceTile
import MSSC.PackKeyProduct

/-! The local radices fit in a mask of the letter width. Their sums
over the keys are exactly the counts used in the correction budget. -/
namespace MSSC.Edition2
namespace Masks.Join.Slice
open Covering.Quota

theorem left_le (s : Slice) : s.left ≤ 2^s.n := by
  apply Nat.le_of_not_gt
  intro bad
  have cap : ways s.r s.u ≤ 2^s.n :=
    Nat.le_trans (ways_le ..) (Nat.pow_le_pow_right Nat.zero_lt_two (ones_le ..))
  exact Nat.not_lt_of_ge cap (quotasL bad).2.2

theorem right_le (s : Slice) : s.right ≤ 2^s.n := by
  apply Nat.le_of_not_gt
  intro bad
  have cap : ways s.s s.v ≤ 2^s.n :=
    Nat.le_trans (ways_le ..) (Nat.pow_le_pow_right Nat.zero_lt_two (ones_le ..))
  exact Nat.not_lt_of_ge cap (quotasR bad).2

end Masks.Join.Slice
namespace Block.Sheet
open Mask Masks

variable {m d r : Nat} (p : Sheet m d r) (a : Addr p.L.t)

theorem tileLeftLe (k : Fin (2^m)) : (p.tile a k).left ≤ 2^m := (p.tile a k).left_le
theorem tileRightLe (k : Fin (2^m)) : (p.tile a k).right ≤ 2^m := (p.tile a k).right_le

variable (w : Binary.Zone) (width : w.n = m) (first : w.i = p.L.need) (second : w.j = p.L.q)
include width first second

theorem tile_eq (k : Fin (2^m)) : p.tile a k = Join.slice w (p.shift a) k.val := by
  have third : w.l = m-p.L.need-p.L.q := by unfold Binary.Zone.n at width; omega
  simp only [tile,Join.slice,width,first,second,third]

theorem tileSumLeft :
    (List.ofFn fun k => (p.tile a k).left).sum = Join.sumLeft w (p.shift a) := by
  simp only [p.tile_eq a w width first second,Join.sumLeft,width]
  exact Dense.sum_nsum _ (fun k => (Join.slice w (p.shift a) k).left)

theorem tileSumRight :
    (List.ofFn fun k => (p.tile a k).right).sum = Join.sumRight w (p.shift a) := by
  simp only [p.tile_eq a w width first second,Join.sumRight,width]
  exact Dense.sum_nsum _ (fun k => (Join.slice w (p.shift a) k).right)

theorem tileSumPairs :
    (List.ofFn fun k => (p.tile a k).left * (p.tile a k).right).sum =
      Join.sumPairs w (p.shift a) := by
  simp only [p.tile_eq a w width first second,Join.sumPairs,width]
  exact Dense.sum_nsum _ (fun k =>
    (Join.slice w (p.shift a) k).left * (Join.slice w (p.shift a) k).right)

end Block.Sheet
end MSSC.Edition2
