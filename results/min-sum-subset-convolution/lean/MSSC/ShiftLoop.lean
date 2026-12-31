import MSSC.ShiftStep

/-! The counter visits the full address list, including repetitions
of the same mask. Only the two quota sources and mask table persist. -/
namespace MSSC.RAM.Flow.ShiftK
open Covering Covering.Tier AxisK

variable {n β k q Q a d H W A : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) {us : List (Mask.Addr s.D.bits)}

def loop := Cmd.loop 16 2 body

def work (s : Plan n) (p : Nat) (us : List (Mask.Addr s.D.bits)) :=
  us.length * (2^n * (ShapeK.keyPrice s.B.length n + 10) + 26) +
    (us.map (s.tallyAddressCost p)).sum + 1

theorem work_cons (u : Mask.Addr s.D.bits) (p : Nat) :
    work s p (u::us) = work s p us + KeyK.price s p u + 19 := by
  rw [work,work,List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul,KeyK.price]
  omega

theorem loop_eval
    (rd : Shared s β k q Q f g h m d) (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q)
    (bits : digits n β q+4 ≤ W) (width : s.D.bits+2*n+2 ≤ W)
    (cur : Cursor m d a us.length A) (tape : QuotaK.Tape m a (masks s us))
    (cap : A+sum s β k Q f g h us ≤ 2^(s.D.bits+2*n))
    (lo : 135*2^n ≤ a) (sep : a+us.length ≤ d-3) (far : Addr H W (KeyK.within s d)) :
    ∃ t l, l ≤ work s (digits n β q) us ∧ Eval H W loop m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = ↑(A+sum s β k Q f g h us : Nat) ∧ Frame s d m t := by
  have pow := Nat.two_pow_pos n
  have reg := far.down (j:=16) (by rw [KeyK.within_eq]; omega)
  induction us generalizing m a A with
  | nil =>
    refine ⟨m,1,?_,.done reg (by simp [cur.left]),cur.zero,cur.one,?_,fun _ _ => rfl⟩
    · simp [work]
    · simpa [sum] using cur.result
  | cons u us ih =>
    have eq : sum s β k Q f g h (u::us) = KeyK.total s u β k Q f g h + sum s β k Q f g h us :=
      List.sum_cons
    rw [eq,← Nat.add_assoc] at cap
    rw [List.length_cons] at cur sep
    rw [masks,List.map_cons,QuotaK.Tape] at tape
    obtain ⟨v,l,time,ev,next,fr⟩ := body_eval s u rd hk pos fits bits width
      cur tape.1 (by omega) lo (by omega) far
    have rest : QuotaK.Tape v (a+1) (masks s us) := by
      apply QuotaK.tape_congr tape.2
      intro j hj top
      rw [List.length_map] at top
      exact fr j (by unfold stable KeyK.kept QuotaK.retained; omega)
    obtain ⟨t,k,lim,run,z,one,out,keep⟩ := ih (transfer s rd (by omega) fr) next rest cap
      (by omega) (by omega)
    refine ⟨_,_,?_,.again reg (by rw [cur.left]; omega) ev (reg.down (by decide))
      (Int.le_of_eq next.zero) run,z,one,?_,fun j hj => (keep j hj).trans (fr j hj)⟩
    · rw [work_cons]
      omega
    · rw [eq,← Nat.add_assoc]
      exact out

end MSSC.RAM.Flow.ShiftK
