import MSSC.ChunkKeys

/-! Read the current mask, consume its reports and advance to the
next address. The stored buffer base remains fixed. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier AxisK ShiftK

variable {n β k q Q d H W b N a y B price : Nat} {f g h : Table n} {m : Mem}
    {s : Plan n} {c : Cmd} {pos : 0 < Q}
    (C : Contract s β k q Q f g h pos H W d y a B price c)
    {ys : List OrderK.Report}

def visit (c : Cmd) := Cmd.seq readMask (.seq (address c) PayK.advance)

theorem Contract.visit (u : Mask.Addr s.D.bits)
    (rd : Shared s β k q Q f g h m d) (cur : Cursor m d b (N+1) y)
    (read : m b = (mask (s.D.D u)).val) (lo : 135*2^n ≤ b) (mid : b+(N+1) ≤ a)
    (past : y ≤ d-3) (far : Addr H W (KeyK.within s d))
    (inv : C.I m (PayK.batch s u β k q pos f g h ++ ys)) :
    ∃ t l, l + C.credit t ≤ 12*KeyK.price s (digits n β q) u +
        price*(PayK.batch s u β k q pos f g h).length + 18 + C.credit m ∧
      Eval H W (ChunkK.visit c) m t l ∧ Cursor t d (b+1) N y ∧ C.I t ys ∧
      PayK.ScanFrame s d a B m t := by
  have pow := Nat.two_pow_pos n
  have endAt := KeyK.within_eq (s:=s) (d:=d)
  have base := ShapeK.base_eq (s:=s) (d:=d)
  have last := far.down (j:=d) (by omega)
  have high := C.high
  have sep := C.endAt
  obtain ⟨v,ev,M,keep⟩ := readMask_eval rd.ptr cur.one cur.src read (by omega) (by omega) last
    (last.down (j:=(mask (s.D.D u)).val) (by have := (mask (s.D.D u)).isLt; omega)).data
  have first : Frame s d m v := by
    intro j hj
    unfold stable KeyK.kept QuotaK.retained at hj
    exact keep _ (by omega) (by omega)
  have sh := transfer s rd (by omega) first
  have init : KeyK.KeyReady s u β k q Q f g h v d :=
    ⟨⟨sh.ptr,M,sh.num,sh.first,sh.second⟩,sh.prepared,sh.modulus⟩
  obtain ⟨input,creditIn⟩ := C.carry inv first
  obtain ⟨w,l,time,run,z,one,rest,fr⟩ := C.address u init
    ((keep (d-1) (by omega) (by omega)).trans cur.total) far input
  have same (j : Nat) (hj : j = 49 ∨ d-3 ≤ j ∧ j < d) :=
    (fr j (by unfold KeyK.kept QuotaK.retained; omega) (by omega) (by omega)
      (by omega) (by omega)).trans (keep j (by omega) (by omega))
  obtain ⟨t,done,cursor,save⟩ := PayK.advance_eval s ((same 49 (by omega)).trans rd.ptr)
    ((same _ (by omega)).trans cur.count) ((same _ (by omega)).trans cur.src)
    ((same _ (by omega)).trans cur.total) z one (by omega) (by omega) past last
  obtain ⟨out,creditOut⟩ := C.carry rest save
  refine ⟨_,_,?_,ev.seq (run.seq done),cursor,out,?_⟩
  · omega
  · intro j hj ne outside
    refine (save j hj).trans (Eq.trans ?_ (first j hj))
    have good := hj.1
    unfold stable at hj
    exact fr j good ne (by omega) outside (by omega)

end MSSC.RAM.Flow.ChunkK
