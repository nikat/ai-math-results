import MSSC.ShiftBuild

/-! A single RAM command for a complete split at one trial modulus.
It consumes compact generators and unmodified slice data. -/
namespace MSSC.RAM.Flow.ShiftK
open Covering Covering.Tier AxisK

variable {n β k q Q a d H W A : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) {us : List (Mask.Addr s.D.bits)}

variable {b : Nat}

def command := Cmd.seq expandAll scan

def cost (s : Plan n) (p : Nat) := tableCost n s.D.bits+6+scanCost s p

theorem cost_le (p : Nat) :
    cost s p ≤ (15*n+24)*2^s.D.bits + 2^s.D.bits*(2^n*(ShapeK.keyPrice s.B.length n+10)+26) +
      s.tallyRecordPrice p*s.records + 2^s.D.bits*2^n*s.tallyKeyPrice p + 15 := by
  have h := tableCost_le n s.D.bits
  have c := s.tally_batch_cost p
  unfold cost scanCost
  omega

theorem command_eval (rd : Compact s m a b d) (p : AxisK.Prepared β k q f g h s.r m)
    (modulus : m 46 = Q) (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q)
    (bits : digits n β q+4 ≤ W) (width : s.D.bits+2*n+2 ≤ W)
    (lo : 135*2^n ≤ a) (mid : a+s.D.bits ≤ b) (sep : b+2^s.D.bits ≤ d-3)
    (far : Addr H W (KeyK.within s d)) :
    ∃ t l, l ≤ cost s (digits n β q) ∧ Eval H W command m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = ↑(answer s β k Q f g h) ∧
      Shared s β k q Q f g h t d ∧ Keeps s b d m t := by
  obtain ⟨v,ev,sh,len,ptr,tape,keep⟩ := expandAll_eval s rd p modulus bits lo mid sep far
  have low : 135*2^n ≤ b := Nat.le_trans lo (Nat.le_trans (Nat.le_add_right ..) mid)
  obtain ⟨t,l,time,run,z,one,out,fr⟩ :=
    scan_eval s sh hk pos fits bits width len ptr tape low sep far
  exact ⟨_,_,Nat.add_le_add_left time _,ev.seq run,z,one,out,
    transfer s sh (Nat.le_trans low (Nat.le_trans (Nat.le_add_right ..) sep)) fr,
    fun i hi => (fr i hi.1).trans (keep i hi)⟩

theorem linked {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc (command.emit pc)) (start : At H W pc m state)
    (rd : Compact s m a b d) (p : AxisK.Prepared β k q f g h s.r m)
    (modulus : m 46 = Q) (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q)
    (bits : digits n β q+4 ≤ W) (width : s.D.bits+2*n+2 ≤ W)
    (lo : 135*2^n ≤ a) (mid : a+s.D.bits ≤ b) (sep : b+2^s.D.bits ≤ d-3)
    (far : Addr H W (KeyK.within s d)) :
    ∃ t l, let result := RAM.run prog state l
      At H W (pc+command.size) t result ∧ l ≤ cost s (digits n β q) ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = ↑(answer s β k Q f g h) ∧
      Shared s β k q Q f g h t d ∧ Keeps s b d m t ∧
      result.elapsed ≤ state.elapsed+l*W^2 ∧ space result ≤ H*W := by
  obtain ⟨t,l,time,ev,z,one,out,sh,fr⟩ :=
    command_eval s rd p modulus hk pos fits bits width lo mid sep far
  obtain ⟨done,elapsed,mem⟩ := ev.cost code start
  exact ⟨_,_,done,time,z,one,out,sh,fr,elapsed,mem⟩

end MSSC.RAM.Flow.ShiftK
