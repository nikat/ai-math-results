import MSSC.PayCollect

/-! The reporting call restores the genuine capacity, returns the
number of pairs and preserves the mask tape for the weight table. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Tier AxisK ShiftK

variable {n β k q Q a b d H W A N : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) {us : List (Mask.Addr s.D.bits)}

def report := Cmd.seq collect reset

variable {cap : Nat}

theorem report_eval
    (rd : Shared s β k q Q f g h m d) (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q)
    (bits : digits n β q+4 ≤ W)
    (len : m (d-3) = ↑(2^s.D.bits : Nat)) (ptr : m (d-2) = a)
    (tape : QuotaK.Tape m a (masks s (addresses s.D.bits))) (dst : m 55 = b)
    (limit : m (d-6) = cap) (fit : Data W (cap : Int))
    (lo : 135*2^n ≤ a) (mid : a+2^s.D.bits ≤ b) (sep : b+2*answer s β k Q f g h ≤ d-6)
    (far : Addr H W (KeyK.within s d)) :
    let C := answer s β k Q f g h
    ∃ t l, ∃ ds : List OrderK.Report, l ≤ reportTime s (digits n β q) C+8 ∧ Eval H W report m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 38 = b ∧ t 39 = ds.length ∧ t 55 = cap ∧
      OrderK.PairsTape t b ds ∧ ds.Perm (outputs s β k q pos f g h (addresses s.D.bits)) ∧
      ScanFrame s d b C m t := by
  have pow := Nat.two_pow_pos n
  have M := Nat.two_pow_pos s.D.bits
  have large : 135 ≤ b := by omega
  have last := far.down (j:=d) (by rw [KeyK.within_eq];omega)
  let C := answer s β k Q f g h
  have card : (outputs s β k q pos f g h (addresses s.D.bits)).length = C :=
    CellSumK.allTags_length s pos (X β k f g h s.r) (Y β k f g h s.r) (Z β k f g h s.r)
      (digits n β q)
  obtain ⟨v,l,ds,time,run,z,o,start,stop,read,perm,keep⟩ :=
    collect_eval s rd hk pos fits bits len ptr tape dst lo mid (by omega) far
  have same (j : Nat) (hj : j = 49 ∨ j = d-6) :=
    keep j (by unfold stable KeyK.kept QuotaK.retained; omega) (by omega) (by omega)
  obtain ⟨t,ev,src,num,c,safe⟩ := reset_eval ((same 49 (by omega)).trans rd.ptr)
    z o stop start ((same _ (by omega)).trans limit) large sep last fit
  refine ⟨_,_,ds,Nat.add_le_add_right time _,run.seq ev,
    (safe 2 (by decide) (by decide) (by decide) (by decide)).trans z,
    (safe 3 (by decide) (by decide) (by decide) (by decide)).trans o,src,?_,c,?_,perm,?_⟩
  · rw [perm.length_eq,card]; exact num
  · exact read.congr fun j hj _ => safe j (by omega) (by omega) (by omega) (by omega)
  · intro j hj ne off
    refine Eq.trans ?_ (keep j hj ne off)
    have h₁ := hj.1.1
    unfold QuotaK.retained at h₁
    exact safe j (by omega) (by omega) (by omega) ne

end MSSC.RAM.Flow.PayK
