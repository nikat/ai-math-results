import MSSC.PayVisit

/-! Reuse the group buffers for each address and append its reports
in the free part of the output tape. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Tier AxisK ShiftK

variable {n β k q Q a b d H W A N : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) {us : List (Mask.Addr s.D.bits)}

def visits := Cmd.loop 16 2 visit

theorem visits_eval
    (rd : Shared s β k q Q f g h m d) (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q)
    (bits : digits n β q+4 ≤ W)
    (cur : Cursor m d a us.length A) (tape : QuotaK.Tape m a (masks s us))
    (dst : m 55 = b) (lo : 135*2^n ≤ a) (mid : a+us.length ≤ A) (past : A ≤ b)
    (sep : b+2*(outputs s β k q pos f g h us).length ≤ d-3) (far : Addr H W (KeyK.within s d)) :
    let xs := outputs s β k q pos f g h us
    ∃ t l ds, l ≤ 2*work s (digits n β q) us + 20*xs.length ∧ Eval H W visits m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t (d-1) = A ∧ t 55 = ↑(b+2*xs.length : Nat) ∧
      OrderK.PairsTape t b ds ∧ ds.Perm xs ∧ ScanFrame s d b xs.length m t := by
  have pow := Nat.two_pow_pos n
  have reg := far.down (j:=16) (by rw [KeyK.within_eq]; omega)
  induction us generalizing m a b with
  | nil =>
    refine ⟨m,1,[],?_,.done reg (by simp [cur.left]),cur.zero,cur.one,cur.total,
      ?_,trivial,.refl _,fun _ _ _ _ => rfl⟩
    · simp [work,outputs]
    · simpa [outputs] using dst
  | cons u us ih =>
    let xs := batch s u β k q pos f g h
    let ys := outputs s β k q pos f g h us
    have eq : outputs s β k q pos f g h (u::us) = xs ++ ys := List.flatMap_cons
    rw [eq,List.length_append] at sep
    rw [List.length_cons] at cur mid
    rw [masks,List.map_cons,QuotaK.Tape] at tape
    have low : 135*2^n ≤ b := by omega
    have room : b+2*xs.length ≤ d-3 := by omega
    obtain ⟨v,l,ds,time,ev,next,ptr,first,perm,fr⟩ := visit_eval s u rd hk pos fits bits
      cur tape.1 dst lo mid past room far
    have rest : QuotaK.Tape v (a+1) (masks s us) := by
      apply QuotaK.tape_congr tape.2
      intro j hj top
      rw [List.length_map] at top
      exact fr j (by unfold stable KeyK.kept QuotaK.retained; omega) (by omega) (by omega)
    have space : b+2*xs.length+2*ys.length ≤ d-3 := by omega
    obtain ⟨t,r,es,lim,run,z,one,out,stop,second,perm',keep⟩ :=
      ih (scan_carry s rd low room fr) next rest ptr (by omega) (by omega) (by omega) space
    have prev : OrderK.PairsTape t b ds := by
      apply first.congr
      intro j hj top
      rw [perm.length_eq] at top
      change j < b+2*xs.length at top
      exact keep j (by unfold stable KeyK.kept QuotaK.retained; omega) (by omega) (.inl top)
    dsimp only
    rw [eq,List.length_append]
    refine ⟨_,_,ds++es,?_,.again reg (by rw [cur.left]; omega) ev (reg.down (by decide))
      (Int.le_of_eq next.zero) run,z,one,out,?_,pairs_append prev ?_,perm.append perm',?_⟩
    · rw [work_cons]
      change l ≤ 2*KeyK.price s (digits n β q) u+20*xs.length+18 at time
      change r ≤ 2*work s (digits n β q) us + 20*ys.length at lim
      omega
    · rw [Nat.mul_add,← Nat.add_assoc]
      exact stop
    · rw [perm.length_eq]
      exact second
    · intro j hj ne outside
      change ScanFrame s d (b+2*xs.length) ys.length v t at keep
      change ScanFrame s d b xs.length m v at fr
      exact (keep j hj ne (by omega)).trans (fr j hj ne (by omega))

end MSSC.RAM.Flow.PayK
