import MSSC.ChunkJob

/-! All mutations in a key step and an intermediate payment lie
inside one interval ending before the cap and the scan cursors. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK

variable {n H W d y a M w cap ans D G C : Nat} {m t : Mem}
    {xs ys zs ds : List OrderK.Report}
namespace Job
variable {P : Job n}
variable (ok : P.Sound H W)
include ok


theorem Sound.lo : 135 ≤ P.a := Nat.le_trans (Nat.le_mul_of_pos_right _
  (Nat.two_pow_pos n)) ok.low

theorem Sound.left : 135*2^n ≤ P.start := by
  have := ok.low
  rw [show P.start = scratch n P.a P.M P.L from rfl,scratch_eq]
  omega

theorem Sound.front : P.a+P.M+3*P.L ≤ P.start := by
  rw [show P.start = scratch n P.a P.M P.L from rfl,scratch_eq]
  have := ok.low
  omega

theorem Sound.edge : P.start+2*P.span ≤ P.d-6 := by
  have := ok.room
  rw [reserve_eq] at this
  have pow := Nat.two_pow_pos n
  rw [show P.start = scratch n P.a P.M P.L from rfl,scratch_eq,span]
  omega

theorem Sound.head : P.start ≤ P.q-8 ∧ 135 ≤ P.q ∧ 2*P.L ≤ P.q := by
  have := ok.lo
  rw [show P.start = scratch n P.a P.M P.L from rfl,scratch_eq,q,tags_eq]
  omega

theorem Sound.endAt (le : C ≤ P.L+2^n) :
    P.q+2*C ≤ P.start+2*P.span := by
  rw [show P.start = scratch n P.a P.M P.L from rfl,scratch_eq,span,q,tags_eq]
  have := ok.low
  omega

theorem Sound.stop (le : C ≤ P.L+2^n) : P.q+2*C ≤ P.d-6 :=
  Nat.le_trans (ok.endAt le) ok.edge

end Job
end MSSC.RAM.Flow.ChunkK
