import MSSC.ChunkBounds

/-! The read-only payment template survives a flush, including
the scan's saved pointers. Small register updates and writes to the
unused end of the tag tape also preserve the current balance. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK

variable {n H W d y a M w cap ans D G C : Nat} {m t : Mem}
    {xs ys zs ds : List OrderK.Report}
namespace Job
variable {P : Job n}
variable (ok : P.Sound H W)
include ok


theorem Sound.fixed (src : P.Fixed W m)
    (keep : ∀ j, KeyK.kept j → j ≠ 55 → j < P.start ∨ j = P.d-6 → t j = m j) :
    P.Fixed W t := by
  have lo := ok.lo
  have low := ok.front
  have edge := ok.edge
  have regs (j : Nat) (hj : KeyK.kept j) (lt : j ≤ 49) :=
    keep j hj (by omega) (by omega)
  refine ⟨(regs 0 (by decide) (by decide)).trans src.dim,
    by rw [regs 32 (by decide) (by decide)]; exact src.axis,
    (regs 40 (by decide) (by decide)).trans src.x,(regs 41 (by decide) (by decide)).trans src.y,
    by rw [regs 46 (by decide) (by decide)]; exact src.mod,
    (regs 49 (by decide) (by decide)).trans src.base,
    (keep _ (by unfold KeyK.kept QuotaK.retained; omega) (by omega) (by omega)).trans src.cap,?_⟩
  apply OrderK.raw_congr src.raw
  intro j hj top
  rw [List.length_map] at top
  change j < P.a+P.M+3*P.L at top
  exact keep j (by unfold KeyK.kept QuotaK.retained; omega) (by omega) (by omega)

def Later (P : Job n) (C : Nat) (m t : Mem) :=
  ∀ j, KeyK.kept j → j ≠ 55 → j = P.d-6 ∨ j < P.q+2*C → t j = m j

theorem Sound.stay (cur : P.Current W m D xs ys)
    (keep : P.Later xs.length m t) (dst : t 55 = m 55) : P.Current W t D xs ys := by
  have lo := ok.lo
  have low := ok.front
  have head := ok.head
  refine ⟨ok.fixed cur.fixed (fun j hj ne h => keep j hj ne (by omega)),?_,
    dst.trans cur.dst,?_,cur.balance⟩
  · apply PayK.Header.transfer cur.data (by omega)
    intro j hj top
    exact keep j (by unfold KeyK.kept QuotaK.retained; omega) (by omega) (by omega)
  · apply cur.tape.congr
    intro j hj top
    exact keep j (by unfold KeyK.kept QuotaK.retained; omega) (by omega) (by omega)

theorem Sound.carry {s : Plan n} (pending : P.Pending W m ys)
    (fr : ShiftK.Frame s P.d m t) : P.Pending W t ys ∧ P.credit t = P.credit m := by
  obtain ⟨D,xs,cur,small⟩ := pending
  have past := ok.stop (Nat.le_trans small (Nat.le_add_right ..))
  have lo := ok.lo
  have low := ok.front
  have edge := ok.edge
  have dst := fr 55 (by unfold ShiftK.stable KeyK.kept QuotaK.retained; omega)
  refine ⟨⟨D,xs,ok.stay cur ?_ dst,small⟩,by rw [credit,credit,dst]⟩
  intro j hj _ away
  exact fr j ⟨hj,.inl (by omega)⟩

end Job
end MSSC.RAM.Flow.ChunkK
