import MSSC.ChunkDischarge
import MSSC.ChunkBounds

/-! Settle the pending tail, including the empty tail. This last pass
uses the full normalization factor and restores the original cap. -/
namespace MSSC.RAM.Flow.ChunkK.Job

variable {n H W : Nat} {m : Mem} {P : Job n}

theorem Sound.finalize (ok : P.Sound H W) (p : P.Pending W m [])
    (z : m 2 = 0) (o : m 3 = 1) (src : m (P.d-1) = P.q) :
    ∃ t l, l ≤ P.credit m + P.fee*(P.L+1) ∧ Eval H W (flush true) m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = P.ans ∧ t 55 = P.cap ∧
      (∀ j, QuotaK.retained j → j ≠ 55 →
        j < P.start ∨ P.start+2*P.span ≤ j → t j = m j) := by
  obtain ⟨D,xs,cur,small⟩ := p
  have le : xs.length ≤ P.L+2^n := Nat.le_trans small (Nat.le_add_right ..)
  have eq : D = P.M*P.ans+P.bill xs := by
    rw [cur.balance.eq,show P.bill [] = 0 from rfl,Nat.add_zero]
  obtain ⟨t,l,time,ev,zero,one,ans,cap,_,keep⟩ :=
    ok.discharge (G:=P.ans) cur le z o src true eq
  refine ⟨_,_,?_,ev,zero,one,ans,cap,?_⟩
  · rw [cur.credit,← Nat.mul_add,show xs.length+(P.L+1) = P.L+xs.length+1 by omega]
    exact Nat.le_trans time (final_charge n P.w P.L 44 xs.length)
  · intro j hj ne off
    have := ok.head
    have := ok.endAt le
    exact keep j hj ne (by omega) (by omega)

end MSSC.RAM.Flow.ChunkK.Job
