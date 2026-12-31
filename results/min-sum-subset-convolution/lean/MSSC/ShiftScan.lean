import MSSC.ShiftLoop

/-! Exact count, with an instruction bound independent of the number
of hits at the trial modulus. -/
namespace MSSC.RAM.Flow.ShiftK
open Covering Covering.Tier AxisK

variable {n β k q Q a d H W A : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) {us : List (Mask.Addr s.D.bits)}

def scan := Cmd.seq init loop

def scanCost (s : Plan n) (p : Nat) :=
  2^s.D.bits * (2^n * (ShapeK.keyPrice s.B.length n + 10) + 26) + s.tallyBatchCost p + 9

def answer (s : Plan n) (β k Q : Nat) (f g h : Table n) :=
  s.D.reports s.r s.cuts (fun x y z => ExactFilter.hit Q
    (X β k f g h s.r x+Y β k f g h s.r y-Z β k f g h s.r z))

theorem scan_eval
    (rd : Shared s β k q Q f g h m d) (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q)
    (bits : digits n β q+4 ≤ W) (width : s.D.bits+2*n+2 ≤ W)
    (len : m (d-3) = ↑(2^s.D.bits : Nat)) (ptr : m (d-2) = a)
    (tape : QuotaK.Tape m a (masks s (addresses s.D.bits)))
    (lo : 135*2^n ≤ a) (sep : a+2^s.D.bits ≤ d-3) (far : Addr H W (KeyK.within s d)) :
    ∃ t l, l ≤ scanCost s (digits n β q) ∧ Eval H W scan m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = ↑(answer s β k Q f g h) ∧ Frame s d m t := by
  have pow := Nat.two_pow_pos n
  have hd : 135 ≤ d-3 := Nat.le_trans (Nat.le_mul_of_pos_right _ pow)
    (Nat.le_trans lo (Nat.le_trans (Nat.le_add_right ..) sep))
  have endAt := KeyK.within_eq (s:=s) (d:=d)
  have last := far.down (j:=d) (by omega)
  obtain ⟨v,ev,z,one,rem,acc,val,fr⟩ :=
    init_eval rd.ptr len (Nat.le_trans hd (Nat.sub_le ..)) last (last.down (by omega)).data
  have first : Frame s d m v := by
    intro i hi
    unfold stable KeyK.kept QuotaK.retained at hi
    exact fr i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have state : Cursor v d a (addresses s.D.bits).length 0 := by
    rw [addresses_length]
    have same (i : Nat) (hi : i = d-3 ∨ i = d-2) :=
      fr i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨z,one,rem,(same _ (by omega)).trans len,(same _ (by omega)).trans ptr,acc,val⟩
  have input := QuotaK.tape_congr tape (t:=v) (by
    intro j hj top
    rw [masks,List.length_map,addresses_length] at top
    exact first j (by unfold stable KeyK.kept QuotaK.retained; omega))
  obtain ⟨t,l,time,run,zero,unit,out,keep⟩ := loop_eval s (transfer s rd (Nat.le_trans lo (Nat.le_trans (Nat.le_add_right ..) sep)) first)
    hk pos fits bits width state input (by rw [Nat.zero_add]; exact total_bound s) lo
    (by rw [addresses_length]; exact sep) far
  rw [Nat.zero_add,sum_eq] at out
  refine ⟨_,_,?_,ev.seq run,zero,unit,out,fun j hj => (keep j hj).trans (first j hj)⟩
  rw [work,addresses_length] at time
  unfold scanCost Plan.tallyBatchCost
  omega

end MSSC.RAM.Flow.ShiftK
