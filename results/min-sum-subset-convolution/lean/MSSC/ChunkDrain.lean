import MSSC.ChunkAdd
import MSSC.ChunkDischarge

/-! A full buffer pays for its own settlement. Store the unpaid
remainder in the header and rewind the cursor for the next key. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK

variable {n H W d y a M w cap ans D G C : Nat} {m t : Mem}
    {xs ys zs ds : List OrderK.Report}
namespace Job
variable {P : Job n}
variable (ok : P.Sound H W)
include ok


theorem Sound.drain (cur : P.Current W m D xs ys)
    (le : xs.length ≤ P.L+2^n) (gt : P.L < xs.length)
    (zero : m 2 = 0) (one : m 3 = 1) (start : m (P.d-1) = P.q) :
    ∃ t l, l + P.credit t ≤ P.credit m ∧
      Eval H W (flush false) m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧ P.Pending W t ys ∧
      (∀ j, QuotaK.retained j → j ≠ 55 →
        j < P.start ∨ P.start+2*P.span ≤ j → t j = m j) := by
  let G := P.M*P.ans+P.bill ys
  obtain ⟨eq,bal⟩ := cur.balance.erase
  obtain ⟨t,l,time,run,z,o,_,dst,hdr,fr⟩ :=
    ok.discharge cur le zero one start false (G:=G) eq
  have head := ok.head
  have last := ok.endAt le
  have edge := ok.edge
  have hold (j : Nat) (hj : QuotaK.retained j) (ne : j ≠ 55)
      (off : j < P.start ∨ P.start+2*P.span ≤ j) : t j = m j :=
    fr j hj ne (by omega) (by omega)
  have after : P.Current W t G [] ys :=
    ⟨ok.fixed cur.fixed (fun j hj ne h => hold j hj.1 ne (by omega)),hdr,dst,trivial,bal⟩
  refine ⟨t,l,?_,run,z,o,⟨G,[],after,Nat.zero_le _⟩,hold⟩
  rw [cur.credit,after.credit,List.length_nil,Nat.mul_zero,Nat.add_zero]
  exact Nat.le_trans time (full_charge n P.w P.L 44 (by omega))

end Job
end MSSC.RAM.Flow.ChunkK
