import MSSC.ChunkVisits

/-! A full buffered scan charges the actual passing count even when
the total number of reports exceeds the buffer size. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier AxisK ShiftK

variable {n β k q Q d H W b N a y B price : Nat} {f g h : Table n} {m : Mem}
    {s : Plan n} {c : Cmd} {pos : 0 < Q}
    (C : Contract s β k q Q f g h pos H W d y a B price c)

def scan (c : Cmd) := Cmd.seq PayK.beginScan (visits c)

theorem Contract.scan (rd : Shared s β k q Q f g h m d)
    (len : m (d-3) = ↑(2^s.D.bits : Nat)) (ptr : m (d-2) = b)
    (tape : QuotaK.Tape m b (masks s (addresses s.D.bits))) (dst : m 55 = y)
    (lo : 135*2^n ≤ b) (mid : b+2^s.D.bits ≤ a) (past : y ≤ d-3)
    (far : Addr H W (KeyK.within s d))
    (inv : C.I m (PayK.outputs s β k q pos f g h (addresses s.D.bits))) :
    ∃ t l, l + C.credit t ≤ 12*scanCost s (digits n β q) +
        price*(answer s β k Q f g h) + C.credit m ∧ Eval H W (ChunkK.scan c) m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t (d-1) = y ∧ C.I t [] ∧ PayK.ScanFrame s d a B m t := by
  have pow := Nat.two_pow_pos n
  have M := Nat.two_pow_pos s.D.bits
  have high := C.high
  have endAt := KeyK.within_eq (s:=s) (d:=d)
  have last := far.down (j:=d) (by omega)
  have card : (PayK.outputs s β k q pos f g h (addresses s.D.bits)).length =
      answer s β k Q f g h :=
    CellSumK.allTags_length s pos (X β k f g h s.r) (Y β k f g h s.r) (Z β k f g h s.r)
      (digits n β q)
  obtain ⟨v,ev,cur,_,fr⟩ := PayK.beginScan_eval s rd.ptr len ptr dst
    (by omega) (by omega) past last
  have input := QuotaK.tape_congr tape (t:=v) (by
    intro j hj top
    rw [masks,List.length_map,addresses_length] at top
    exact fr j (by unfold stable KeyK.kept QuotaK.retained; omega))
  obtain ⟨ready,credit⟩ := C.carry inv fr
  obtain ⟨t,l,time,step,z,one,out,done,keep⟩ :=
    C.visits (transfer s rd (by omega) fr) (us:=addresses s.D.bits)
      (by rw [addresses_length]; exact cur) input lo (by rw [addresses_length]; exact mid)
      past far ready
  refine ⟨_,_,?_,ev.seq step,z,one,out,done,
    fun j hj ne off => (keep j hj ne off).trans (fr j hj)⟩
  rw [card,work,addresses_length] at time
  unfold scanCost Plan.tallyBatchCost
  omega

end MSSC.RAM.Flow.ChunkK
