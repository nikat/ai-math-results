import MSSC.PackDispatchCostSum

/-! Each live row pays for both streams, scanning and loop overhead.
The tensor cost is per batch and the offset cost is per true cell. -/
namespace MSSC.Edition2.Dense
open Block Masks Covering.Quota RAM.Flow.LetterK

variable {m d r : ℕ} {p : Sheet m d r}

def Pattern.streamPrice (v : Pattern p) := 2^v.t * 2^(v.n-v.z.n)

def Pattern.tensorPrice (v : Pattern p) (e digit J : ℕ) :=
  2^(v.D+e+(v.D+e+v.b+1)/digit)*J^v.b

namespace Parcel
variable (w : Parcel p)

private theorem suffix (a x : ℕ) (size : a ≤ 2^(m+d)) :
    a^w.v.b * ways w.v.D x ≤ 2^(w.v.n-w.v.z.n) := by
  apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left size _) (ways_le ..))
  rw [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Pattern.n,Nat.add_sub_cancel_left]
  omega

theorem streams :
    let a := w.live*w.v.streamPrice
    0 < a ∧ w.candidates ≤ a ∧ w.xLen ≤ a ∧ w.yLen ≤ a := by
  have x := w.suffix p.L.xs.length w.v.X (by rw [Spec.xs,slice_all]; exact ways_le ..)
  have y := w.suffix p.L.ys.length w.v.Y (by rw [Spec.ys,slice_all]; exact ways_le ..)
  have pos : 0 < w.live * 2^w.v.t := Nat.mul_pos (w.q.live_pos _) (Nat.two_pow_pos _)
  dsimp only [Pattern.streamPrice,xLen,yLen]
  rw [← Nat.mul_assoc w.live]
  exact ⟨Nat.mul_pos pos (Nat.two_pow_pos _),
    w.visits.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)),
    by rw [Nat.mul_assoc (w.live * 2^w.v.t)];exact Nat.mul_le_mul_left _ x,
    y.trans (Nat.le_mul_of_pos_left _ pos)⟩

theorem streams_peak :
    w.live * w.v.streamPrice ≤ 2^(w.v.n+w.v.t) := by
  have le : w.live ≤ 2^w.v.z.n := Nat.pow_le_pow_right (by decide)
    ((min_le_left ..).trans ((Nat.sub_le ..).trans (ones_le ..)))
  apply Nat.le_trans (Nat.mul_le_mul_right _ le)
  rw [Pattern.streamPrice,← Nat.pow_add,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Pattern.n,Nat.add_sub_cancel_left]
  omega

theorem price_extra (e len digit J : ℕ) :
    w.price e len digit J + 1 + 1 ≤ w.v.tensorPrice e digit J +
      w.live*(5*w.v.streamPrice) + w.nTargets*4^len := by
  obtain ⟨a,b,x,y⟩ := w.streams
  rw [price,Nat.mul_left_comm w.live 5]
  change _ ≤ w.paid e digit J + 5*(w.live*w.v.streamPrice) + _
  omega

end Parcel

namespace Dispatch
variable (s : Dispatch p)

private theorem fee_twice {n : ℕ} (positive : 0 < n) (f : Fin n → ℕ) :
    fee n f + 1 ≤ ∑ i, (f i + 1 + 1) := by
  rw [fee,List.sum_ofFn,Finset.sum_add_distrib (f:=fun i => f i + 1),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one]
  exact Nat.add_le_add_left positive _

theorem price_bound (e len digit J : ℕ) :
    s.price e len digit J ≤
      Outer.batches s.v.z (p.L.t*s.v.b) s.v.e s.v.t s.u * s.v.tensorPrice e digit J +
      Outer.rows s.v.z (p.L.t*s.v.b) s.v.e s.v.t * (5*s.v.streamPrice) +
      s.v.cellCount * 4^len := by
  rw [← s.batch_sum,← s.live_sum,← s.target_sum]
  rw [price,fee,List.sum_ofFn]
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  apply Nat.le_trans (fee_twice ((s.q j).chunks_pos _) _)
  have h : s.batches j * s.v.tensorPrice e digit J =
      ∑ _ : s.Batch j, s.v.tensorPrice e digit J := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [h,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => (s.parcel j k).price_extra ..

end Dispatch
end MSSC.Edition2.Dense
