import MSSC.PayAdvance
import MSSC.PayKey

/-! Emit every matching report for one address and advance its mask pointer. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Tier AxisK ShiftK

variable {n β k q Q a b d H W A N : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) {us : List (Mask.Addr s.D.bits)}

def visit := Cmd.seq readMask (.seq address advance)

theorem visit_eval (u : Mask.Addr s.D.bits)
    (rd : Shared s β k q Q f g h m d) (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q)
    (bits : digits n β q+4 ≤ W)
    (cur : Cursor m d a (N+1) A) (read : m a = (mask (s.D.D u)).val)
    (dst : m 55 = b) (lo : 135*2^n ≤ a) (mid : a+(N+1) ≤ A) (past : A ≤ b)
    (sep : b+2*(batch s u β k q pos f g h).length ≤ d-3) (far : Addr H W (KeyK.within s d)) :
    let xs := batch s u β k q pos f g h
    ∃ t l ds, l ≤ 2*KeyK.price s (digits n β q) u + 20*xs.length+18 ∧ Eval H W visit m t l ∧
      Cursor t d (a+1) N A ∧ t 55 = ↑(b+2*xs.length : Nat) ∧
      OrderK.PairsTape t b ds ∧ ds.Perm xs ∧ ScanFrame s d b xs.length m t := by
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
  let xs := batch s u β k q pos f g h
  obtain ⟨w,l,ds,time,run,z,one,next,tape,perm,fr⟩ := address_eval s u init hk pos fits bits
    ((keep 55 (by omega) (by omega)).trans dst) (by omega) sep far
  change KeyFrame s d b xs.length v w at fr
  have same (j : Nat) (hj : j = 49 ∨ d-3 ≤ j ∧ j < d) :=
    (fr j (by unfold KeyK.kept QuotaK.retained; omega) (by omega) (by omega)
      (by change b+2*xs.length ≤ d-3 at sep; omega) (by omega)).trans
      (keep j (by omega) (by omega))
  obtain ⟨t,done,cursor,save⟩ := advance_eval s ((same 49 (by omega)).trans rd.ptr)
    ((same _ (by omega)).trans cur.count) ((same _ (by omega)).trans cur.src)
    ((same _ (by omega)).trans cur.total) z one (by omega) (by omega) (by omega) last
  refine ⟨_,_,ds,?_,ev.seq (run.seq done),cursor,(save 55
    (by unfold stable KeyK.kept QuotaK.retained; omega)).trans next,?_,perm,?_⟩
  · change l ≤ 2*KeyK.price s (digits n β q) u + 20*xs.length at time
    change 5+(l+13) ≤ 2*KeyK.price s (digits n β q) u + 20*xs.length + 18
    omega
  · apply tape.congr
    intro j hj top
    rw [perm.length_eq] at top
    change j < b+2*xs.length at top
    change b+2*xs.length ≤ d-3 at sep
    exact save j (by unfold stable KeyK.kept QuotaK.retained; omega)
  · intro j hj ne outside
    refine (save j hj).trans (Eq.trans ?_ (first j hj))
    have good := hj.1
    unfold stable at hj
    exact fr j good ne (by omega) outside (by omega)

end MSSC.RAM.Flow.PayK
