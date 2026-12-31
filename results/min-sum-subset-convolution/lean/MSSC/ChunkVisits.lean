import MSSC.ChunkVisit

/-! The invariant at a mask boundary contains exactly the reports of
the unvisited addresses. Repeated equal masks retain multiplicity. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier AxisK ShiftK

variable {n β k q Q d H W b N a y B price : Nat} {f g h : Table n} {m : Mem}
    {s : Plan n} {c : Cmd} {pos : 0 < Q}
    (C : Contract s β k q Q f g h pos H W d y a B price c)
    {us : List (Mask.Addr s.D.bits)}

def visits (c : Cmd) := Cmd.loop 16 2 (visit c)

theorem Contract.visits (rd : Shared s β k q Q f g h m d)
    (cur : Cursor m d b us.length y) (tape : QuotaK.Tape m b (masks s us))
    (lo : 135*2^n ≤ b) (mid : b+us.length ≤ a) (past : y ≤ d-3)
    (far : Addr H W (KeyK.within s d))
    (inv : C.I m (PayK.outputs s β k q pos f g h us)) :
    ∃ t l, l + C.credit t ≤ 12*work s (digits n β q) us +
        price*(PayK.outputs s β k q pos f g h us).length + C.credit m ∧
      Eval H W (ChunkK.visits c) m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧ t (d-1) = y ∧
      C.I t [] ∧ PayK.ScanFrame s d a B m t := by
  have pow := Nat.two_pow_pos n
  have reg := far.down (j:=16) (by rw [KeyK.within_eq]; omega)
  have sep := C.endAt
  induction us generalizing m b with
  | nil =>
    exact ⟨m,1,by simp [work,PayK.outputs],.done reg (by simp [cur.left]),cur.zero,cur.one,
      cur.total,inv,fun _ _ _ _ => rfl⟩
  | cons u us ih =>
    have eq : PayK.outputs s β k q pos f g h (u::us) =
        PayK.batch s u β k q pos f g h ++ PayK.outputs s β k q pos f g h us :=
      List.flatMap_cons
    rw [eq] at inv ⊢
    rw [List.length_cons] at cur mid
    rw [masks,List.map_cons,QuotaK.Tape] at tape
    obtain ⟨v,l,time,ev,next,input,fr⟩ := C.visit u rd cur tape.1 lo mid past far inv
    have rest : QuotaK.Tape v (b+1) (masks s us) := by
      apply QuotaK.tape_congr tape.2
      intro j hj top
      rw [List.length_map] at top
      exact fr j (by unfold stable KeyK.kept QuotaK.retained; omega) (by omega) (by omega)
    obtain ⟨t,r,lim,run,z,one,out,done,keep⟩ :=
      ih (PayK.scan_carry s rd C.low (by omega) fr) next rest (by omega) (by omega) input
    refine ⟨_,_,?_,.again reg (by rw [cur.left]; omega) ev (reg.down (by decide))
      (Int.le_of_eq next.zero) run,z,one,out,done,
      fun j hj ne outside => (keep j hj ne outside).trans (fr j hj ne outside)⟩
    rw [work_cons,List.length_append,Nat.mul_add price]
    omega

end MSSC.RAM.Flow.ChunkK
