import MSSC.PayVisits
import MSSC.PayBudget
import MSSC.PayReset

/-! Generate the report tape from the mask list and the shared
quota descriptions. Restore the capacity for the scoring round. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Tier AxisK ShiftK

variable {n β k q Q a b d H W A N : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) {us : List (Mask.Addr s.D.bits)}

def collect := Cmd.seq beginScan visits

theorem collect_eval
    (rd : Shared s β k q Q f g h m d) (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q)
    (bits : digits n β q+4 ≤ W)
    (len : m (d-3) = ↑(2^s.D.bits : Nat)) (ptr : m (d-2) = a)
    (tape : QuotaK.Tape m a (masks s (addresses s.D.bits))) (dst : m 55 = b)
    (lo : 135*2^n ≤ a) (mid : a+2^s.D.bits ≤ b) (sep : b+2*answer s β k Q f g h ≤ d-3)
    (far : Addr H W (KeyK.within s d)) :
    let C := answer s β k Q f g h
    ∃ t l ds, l ≤ reportTime s (digits n β q) C ∧ Eval H W collect m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t (d-1) = b ∧ t 55 = ↑(b+2*C : Nat) ∧
      OrderK.PairsTape t b ds ∧ ds.Perm (outputs s β k q pos f g h (addresses s.D.bits)) ∧
      ScanFrame s d b C m t := by
  have pow := Nat.two_pow_pos n
  have M := Nat.two_pow_pos s.D.bits
  have endAt := KeyK.within_eq (s:=s) (d:=d)
  have last := far.down (j:=d) (by omega)
  have card : (outputs s β k q pos f g h (addresses s.D.bits)).length =
      answer s β k Q f g h :=
    CellSumK.allTags_length s pos (X β k f g h s.r) (Y β k f g h s.r) (Z β k f g h s.r)
      (digits n β q)
  obtain ⟨v,ev,cur,start,fr⟩ := beginScan_eval s rd.ptr len ptr dst (by omega) mid (by omega) last
  have input := QuotaK.tape_congr tape (t:=v) (by
    intro j hj top
    rw [masks,List.length_map,addresses_length] at top
    exact fr j (by unfold stable KeyK.kept QuotaK.retained; omega))
  have run := visits_eval s (transfer s rd (by omega) fr) hk pos fits bits
    (us:=addresses s.D.bits) (by rw [addresses_length]; exact cur) input start lo
    (by rw [addresses_length]; exact mid) (Nat.le_refl b) (by rw [card]; exact sep) far
  dsimp only at run
  rw [card] at run
  obtain ⟨t,l,ds,time,step,z,one,out,stop,read,perm,keep⟩ := run
  refine ⟨_,_,ds,?_,ev.seq step,z,one,out,stop,read,perm,
    fun j hj ne off => (keep j hj ne off).trans (fr j hj)⟩
  rw [work,addresses_length] at time
  unfold reportTime scanCost Plan.tallyBatchCost
  omega

end MSSC.RAM.Flow.PayK
