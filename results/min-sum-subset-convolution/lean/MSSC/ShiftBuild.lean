import MSSC.ShiftScan
import MSSC.ShiftEncoding
import MSSC.ShiftTable
import MSSC.ShiftLink

/-! The input contains one word per generator and two copies of
the original coordinates. There is no per-address input. -/
namespace MSSC.RAM.Flow.ShiftK
open Covering Covering.Tier AxisK

variable {n β k q Q a d H W A : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) {us : List (Mask.Addr s.D.bits)}

variable {b : Nat}

structure Compact (m : Mem) (a b d : Nat) : Prop where
  addr : m 49 = d
  src : m 24 = a
  len : m 25 = s.D.bits
  dst : m 28 = b
  read : QuotaK.Tape m a (basis s.D)
  data : QuotaK.Tape m (d+1) (dataWords s)

def expandAll := Cmd.seq buildTable header

def saved (s : Plan n) (b d j : Nat) :=
  stable s d j ∧ (j < b ∨ b+2^s.D.bits ≤ j)

def Keeps (s : Plan n) (b d : Nat) (m t : Mem) := ∀ j, saved s b d j → t j = m j

theorem expandAll_eval (rd : Compact s m a b d) (p : AxisK.Prepared β k q f g h s.r m)
    (modulus : m 46 = Q) (bits : digits n β q+4 ≤ W)
    (lo : 135*2^n ≤ a) (mid : a+s.D.bits ≤ b) (sep : b+2^s.D.bits ≤ d-3)
    (far : Addr H W (KeyK.within s d)) :
    ∃ t, Eval H W expandAll m t (tableCost n s.D.bits+6) ∧
      Shared s β k q Q f g h t d ∧ t (d-3) = ↑(2^s.D.bits : Nat) ∧ t (d-2) = b ∧
      QuotaK.Tape t b (masks s (addresses s.D.bits)) ∧ Keeps s b d m t := by
  have pow := Nat.two_pow_pos n
  have endAt := KeyK.within_eq (s:=s) (d:=d)
  have low : 135*2^n ≤ b := Nat.le_trans lo (Nat.le_trans (Nat.le_add_right ..) mid)
  have large : 135*2^n ≤ d-3 := Nat.le_trans low (Nat.le_trans (Nat.le_add_right ..) sep)
  have nc : b ≤ d-3 := Nat.le_trans (Nat.le_add_right ..) sep
  have last := far.down (j:=d) (by omega)
  obtain ⟨v,ev,tape,len,dst,fr⟩ :=
    basis_eval s.D p.scaled.arrays.size rd.src rd.len rd.dst rd.read
      (by omega) mid (last.down (Nat.le_trans sep (Nat.sub_le ..))) (by unfold digits at bits; omega)
  obtain ⟨t,go,num,src,save⟩ := header_eval ((fr 49 (by decide) (by omega)).trans rd.addr) dst len
    (by omega) sep last
  have same (j : Nat) (hj : QuotaK.retained j) (away : j < b ∨ d < j) : t j = m j := by
    clear src num dst len
    unfold QuotaK.retained at hj
    exact (save j (by omega) (by omega) (by omega)).trans (fr j hj (by omega))
  have data := QuotaK.tape_congr rd.data (t:=t) (fun j hj _ =>
    same j (by unfold QuotaK.retained; omega) (by omega))
  obtain ⟨ct,first,second⟩ := dataWords_spec s data
  have prep := p.transfer (t:=t) (fun j hj =>
    same j (by unfold QuotaK.retained; omega) (by omega))
  refine ⟨_,ev.seq go,⟨(same 49 (by decide) (by omega)).trans rd.addr,
    ct,first,second,prep,(same 46 (by decide) (by omega)).trans modulus⟩,num,src,
    QuotaK.tape_congr tape ?_,?_⟩
  · intro j hj top
    clear src num dst len
    rw [masks,List.length_map,addresses_length] at top
    exact save j (by omega) (by omega) (by omega)
  · intro j hj
    refine Eq.trans ?_ (fr j hj.1.1.1 hj.2)
    unfold saved stable KeyK.kept QuotaK.retained at hj
    exact save j (by omega) (by omega) (by omega)

end MSSC.RAM.Flow.ShiftK
