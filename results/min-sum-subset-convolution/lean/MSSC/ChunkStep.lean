import MSSC.ChunkCheck

/-! Process one key. A newly emitted report carries the maximum future
cost of flushing it, so the step price includes that cost just once. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK

variable {n H W d y a M w cap ans D G C : Nat} {m t : Mem}
    {xs ys zs ds : List OrderK.Report}
namespace Job
variable {P : Job n}

variable {β k q Q : Nat} {f g h : Table n} (s : Plan n)

def Sound.contract (ok : P.Sound H W) (f g h : Table n)
    (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q) (bits : AxisK.digits n β q+4 ≤ W)
    (far : Addr H W (KeyK.within s P.d)) :
    Contract s β k q Q f g h pos H W P.d P.q P.start P.span (20+P.fee) step where
  low := ok.left
  high := Nat.le_trans ok.head.1 (Nat.sub_le ..)
  endAt := ok.edge
  I := P.Pending W
  credit := P.credit
  perm := fun p h => p.perm h
  carry := fun p fr => ok.carry p fr
  step := by
    intro u m r ys rd z o key small ptr pending
    obtain ⟨D,xs,cur,bound⟩ := pending
    let ds := PayK.expected s u β k q pos f g h r
    have tot : xs.length+ds.length ≤ P.L+2^n :=
      Nat.add_le_add bound (expected_bound s u β k q pos f g h r)
    have endAt := ok.stop tot
    have start := ok.left
    have head := ok.head
    have pow := Nat.two_pow_pos n
    obtain ⟨v,l,zs,time,ev,z',o',key',dst,tape,perm,fr⟩ :=
      PayK.keyStep_eval s u rd hk pos fits bits o key small cur.dst
        (by omega) (by change P.q+2*xs.length+2*ds.length ≤ P.d-3; omega) far
    have le : (xs ++ zs).length ≤ P.L+2^n := by
      rw [List.length_append,perm.length_eq]
      exact tot
    have mid := ok.append cur le dst tape perm fr
    have base := ShapeK.base_eq (s:=s) (d:=P.d)
    change PayK.KeyFrame s P.d (P.q+2*xs.length) ds.length m v at fr
    have src := fr (P.d-1) (by unfold KeyK.kept QuotaK.retained; omega)
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨t,j,cost,run,z'',o'',after,keep⟩ :=
      ok.check_eval mid le z' o' (src.trans ptr)
    refine ⟨t,_,?_,ev.seq run,z'',o'',(keep 43 (by decide) (by decide) (by omega)).trans key',
      after,?_⟩
    · rw [mid.credit,List.length_append,perm.length_eq,Nat.mul_add] at cost
      rw [cur.credit,Nat.add_mul (20 : Nat)]
      omega
    · intro i hi ne nd off away
      have := ok.endAt tot
      exact (keep i hi.1 ne off).trans (fr i hi ne nd (by omega) away)

end Job
end MSSC.RAM.Flow.ChunkK
