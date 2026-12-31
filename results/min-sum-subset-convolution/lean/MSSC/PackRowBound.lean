import MSSC.PackRowCount
import MSSC.PackMapBudget

/-! The actual orbit ranks used by the RAM have a total kernel
cost controlled by the fourth selected metric. -/
namespace MSSC.Edition2.Masks
open Binary Mask RAM.Flow.Butterfly Covering.Quota

theorem nonzero_cast (f : Nat → Nat) (t : Nat) :
    (↑(nsum f (2^t)) : Int) - f 0 =
    nonzero (fun a : Addr t => (↑(f (offset a)) : Int)) := by
  rw [nonzero,zero_offset,nsum_cast,← tally_eq]
  congr 1
  exact tally_congr _ _ _ fun j hj => by rw [offset_unravel hj]

theorem unit_records (r b : Nat) (a : Addr (r*b)) :
    ((Cost.constant r).repeated b).records a = 1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change ((Cost.constant r).repeated b).records (Binary.low _ _ a) * 1 = _
    rw [ih,Int.mul_one]

theorem low_mask (z : Zone) (w e t : Nat) (a : Addr t) :
    Binary.low z.n w (image (w:=z.n+w) e a) = unravel z.n (Outer.mask z w e t (offset a)) := by
  rw [Binary.low,image,offset_unravel (act_lt ..)]
  rfl

namespace Outer
variable (z : Zone) (r b e t : Nat)

theorem weight :
    (↑(kernels z (r*b) e t) : Int) - ways z.n z.j ≤
      nonzero (fun a : Addr t =>
        (z.K.pair ((Cost.constant r).repeated b)).records (image e a)) := by
  have h : mask z (r*b) e t 0 = 0 := by
    have u : act (z.n+r*b) e 0 t = 0 := (act_linear _ _ _).zero
    rw [mask,u,Nat.zero_mod]
  let f := fun a => Join.sumK z (mask z (r*b) e t a)
  rw [sum,show ways z.n z.j = f 0 by dsimp [f];rw [h,empty],nonzero_cast]
  apply nonzero_mono
  intro a
  simp only [Cost.pair,unit_records,Int.mul_one,low_mask]
  exact Join.charge_kernel (mask_lt ..)

theorem charge (good : z.K.Charge (Cost.constant r) b (image (t:=t) e)) :
    2^z.n * (((↑(kernels z (r*b) e t) : Int)-ways z.n z.j)*↑z.K.scale)
      ≤ (2^t-1)*4*z.K.score.total := by
  have h := weight z r b e t
  have one : (Cost.constant r).scale = 1 := rfl
  have c : (Cost.constant r).score.total = 2^r := Metric.total_constant _
  unfold Cost.Charge at good
  rw [one,Nat.one_pow,Nat.mul_one,c,← Int.pow_mul,Int.pow_add] at good
  have pos : 0 < (2:Int)^(r*b) := Int.pow_pos (by decide)
  have m := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right h
    (Int.natCast_nonneg z.K.scale)) (Int.le_of_lt
      (show 0 < (2:Int)^(z.n+r*b) from Int.pow_pos (by decide)))
  rw [Int.pow_add] at m
  have f := Int.le_trans m good
  rw [Int.mul_right_comm _ ((2:Int)^(r*b)),← Int.mul_assoc ((2^t-1)*4)] at f
  exact Int.le_of_mul_le_mul_right f pos

end Outer
end MSSC.Edition2.Masks
