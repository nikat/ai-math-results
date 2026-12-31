import MSSC.ShiftFrame

/-! Read one mask, count its keys and advance the address cursor. -/
namespace MSSC.RAM.Flow.ShiftK
open Covering Covering.Tier AxisK

variable {n β k q Q a d H W A : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) {us : List (Mask.Addr s.D.bits)}

structure Cursor (m : Mem) (d a N A : Nat) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  left : m 16 = N
  count : m (d-3) = N
  src : m (d-2) = a
  total : m (d-1) = A
  result : m 27 = A

def body := Cmd.seq readMask (.seq KeyK.command finish)

theorem body_eval (u : Mask.Addr s.D.bits)
    (rd : Shared s β k q Q f g h m d) (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q)
    (bits : digits n β q+4 ≤ W) (width : s.D.bits+2*n+2 ≤ W)
    (cur : Cursor m d a (us.length+1) A) (read : m a = (mask (s.D.D u)).val)
    (cap : A+KeyK.total s u β k Q f g h ≤ 2^(s.D.bits+2*n))
    (lo : 135*2^n ≤ a) (sep : a+us.length+1 ≤ d-3) (far : Addr H W (KeyK.within s d)) :
    ∃ t l, l ≤ KeyK.price s (digits n β q) u + 17 ∧ Eval H W body m t l ∧
      Cursor t d (a+1) us.length (A+KeyK.total s u β k Q f g h) ∧ Frame s d m t := by
  have pow := Nat.two_pow_pos n
  have endAt := KeyK.within_eq (s:=s) (d:=d)
  have base := ShapeK.base_eq (s:=s) (d:=d)
  have last := far.down (j:=d) (by omega)
  obtain ⟨v,ev,M,keep⟩ := readMask_eval rd.ptr cur.one cur.src read (by omega) (by omega) last
    (last.down (j:=(mask (s.D.D u)).val) (by have := (mask (s.D.D u)).isLt; omega)).data
  have first : Frame s d m v := by
    intro j hj
    unfold stable KeyK.kept QuotaK.retained at hj
    exact keep _ (by omega) (by omega)
  have sh := transfer s rd (by omega) first
  have init : KeyK.KeyReady s u β k q Q f g h v d :=
    ⟨⟨sh.ptr,M,sh.num,sh.first,sh.second⟩,sh.prepared,sh.modulus⟩
  obtain ⟨w,l,time,run,z,one,count,fr⟩ :=
    KeyK.command_eval s u init hk pos fits bits (by omega) far
  have same (j : Nat) (hj : j = 49 ∨ d-3 ≤ j ∧ j < d) :=
    (fr j (by unfold KeyK.kept QuotaK.retained; omega) (by omega) (by omega)).trans
      (keep j (by omega) (by omega))
  obtain ⟨t,done,left,next,total,reg,out,zero,unit,save⟩ :=
    finish_eval ((same 49 (by omega)).trans rd.ptr)
      ((same _ (by omega)).trans cur.count) ((same _ (by omega)).trans cur.src)
      ((same _ (by omega)).trans cur.total) count z one (by omega) (by omega) last
      (last.down (by omega)).data (fit width (by omega)) (fit width cap)
  refine ⟨_,_,by omega,ev.seq (run.seq done),⟨zero,unit,reg,left,next,total,out⟩,?_⟩
  intro j hj
  refine Eq.trans ?_ (first j hj)
  have good := hj.1
  unfold stable KeyK.kept QuotaK.retained at hj
  exact (save j (by omega) (by omega) (by omega) (by omega) (by omega)).trans
    (fr j good (by omega) (by omega))

end MSSC.RAM.Flow.ShiftK
