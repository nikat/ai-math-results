import MSSC.ChunkScan
import MSSC.ChunkStep
import MSSC.ChunkFinal
import MSSC.ChunkPrepare
import MSSC.ChunkInitial

/-! The buffered scan plus the last payment computes the exact
count. Its cost depends on the actual number of reports, while
the input workspace is sized only by the number of labels. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK ExactFilter

variable {n β k q i V J H W b a d : Nat} {f g h : Table n} {m : Mem}
    {ls : List (Join.Label n)}
    (s : Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool) (maps : Nat → MapSpec n)

def finishScan := Cmd.seq (scan step) (flush true)
def correction := Cmd.seq prepare finishScan

def finishCost (p L C : Nat) :=
  let fee := rate n (2*n+s.D.bits)+44
  12*ShiftK.scanCost s p + (20+fee)*C + fee*(L+1)

def cost (p L C : Nat) := prepareTime n (2^s.D.bits) L + finishCost s p L C

local notation "P" => task s F opened maps β k f g h i V a d ls
local notation "st" => s.stagePlan F maps i

theorem finishScan_eval
    (rd : PayK.Ready s F opened maps β k q f g h i V J H W b a d (storage n ls.length) m ls)
    (whole : s.Whole F) (hk : k ≤ β) (pos : 0 < V) (width : 2*n+2*(maps i).bits+7 ≤ W)
    (bits : AxisK.digits n β q+4 ≤ W) (fits : V ≤ 2^q)
    (raw : OrderK.Raw m (a+2^(maps i).bits)
      (ls.map fun l => (cellIndex l,0,(weight s F maps i l : Int)))) :
    ∃ t l, l ≤ finishCost st (AxisK.digits n β q) ls.length (ShiftK.answer st β k V f g h) ∧
      Eval H W finishScan m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 27 = (P).ans ∧ t 55 = (P).cap ∧
      PayK.ScanFrame st d (P).start (P).span m t := by
  obtain ⟨ok,pending,zero⟩ := initial s F opened maps rd whole pos width bits fits raw
  let C := ok.contract st f g h hk pos fits bits rd.far
  have mid : a+2^(maps i).bits ≤ (P).start :=
    Nat.le_trans (Nat.le_add_right ..) ok.front
  have past : (P).q ≤ d-3 :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) (ok.stop (C:=0) (Nat.zero_le _)))
      (by change d-6 ≤ d-3; omega)
  obtain ⟨u,l,time,ev,z,o,src,final,fr⟩ :=
    C.scan rd.shared rd.count rd.ptr rd.masks rd.dst rd.lo mid past rd.far pending
  obtain ⟨t,j,endTime,run,z',o',res,cap,keep⟩ := ok.finalize final z o src
  refine ⟨_,_,?_,ev.seq run,z',o',res,cap,?_⟩
  · change l + (P).credit u ≤ 12*ShiftK.scanCost st (AxisK.digits n β q) +
      (20+(P).fee)*ShiftK.answer st β k V f g h + (P).credit m at time
    rw [zero,Nat.add_zero] at time
    change l+j ≤ 12*ShiftK.scanCost st (AxisK.digits n β q) +
      (20+(P).fee)*ShiftK.answer st β k V f g h + (P).fee*((P).L+1)
    omega
  · intro j hj ne h
    exact (keep j hj.1.1 ne h).trans (fr j hj ne h)

end MSSC.RAM.Flow.ChunkK
