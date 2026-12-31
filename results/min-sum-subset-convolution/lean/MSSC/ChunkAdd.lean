import MSSC.ChunkCarry
import MSSC.ChunkBalance

/-! A group emission changes the cursor and extends the tag tape.
The accumulated balance does not change until a flush. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK

variable {n H W d y a M w cap ans D G C : Nat} {m t : Mem}
    {xs ys zs ds : List OrderK.Report}
namespace Job
variable {P : Job n}
variable (ok : P.Sound H W)
include ok


theorem Sound.append {s : Plan n}
    (cur : P.Current W m D xs (ds ++ ys))
    (len : (xs ++ zs).length ≤ P.L+2^n)
    (dst : t 55 = ↑(P.q+2*xs.length+2*ds.length : Nat))
    (tape : OrderK.PairsTape t (P.q+2*xs.length) zs) (perm : zs.Perm ds)
    (fr : PayK.KeyFrame s P.d (P.q+2*xs.length) ds.length m t) :
    P.Current W t D (xs ++ zs) ys := by
  have lo := ok.lo
  have low := ok.front
  have head := ok.head
  have endAt := ok.stop len
  rw [List.length_append,perm.length_eq] at endAt
  have base := ShapeK.base_eq (s:=s) (d:=P.d)
  have keep : P.Later xs.length m t := by
    intro j hj ne good
    exact fr j hj ne (by omega) (by omega) (by omega)
  refine ⟨ok.fixed cur.fixed (fun j hj ne h => keep j hj ne (by omega)),?_,?_,?_,
    cur.balance.add perm⟩
  · apply PayK.Header.transfer cur.data (by omega)
    intro j hj top
    exact keep j (by unfold KeyK.kept QuotaK.retained; omega) (by omega) (by omega)
  · rw [List.length_append,perm.length_eq,Nat.mul_add,← Nat.add_assoc]
    exact dst
  · apply PayK.pairs_append _ tape
    apply cur.tape.congr
    intro j hj top
    exact keep j (by unfold KeyK.kept QuotaK.retained; omega) (by omega) (by omega)

end Job
end MSSC.RAM.Flow.ChunkK
