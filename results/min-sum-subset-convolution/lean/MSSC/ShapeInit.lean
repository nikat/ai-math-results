import MSSC.ShapePair
import MSSC.ShapeOpen
import MSSC.ShapeAnd
import MSSC.ShapeDecode

/-! All per-key parameters come from a shared source and two masks.
Cell d+2 is reserved for the caller's accumulator. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota Covering.Tier

variable {n H W a b c d : Nat} {m t : Mem}
  (s : Plan n) (u : Mask.Addr s.D.bits) (g : Index n)


def beginKey := Cmd.seq prologue (.seq land decode)

def base (s : Plan n) (d : Nat) := descB d s.B.length n

structure Fixed (m : Mem) (d : Nat) : Prop where
  ptr : m 49 = d
  maskVal : m d = (mask (s.D.D u)).val
  num : m (d+1) = s.B.length
  first : Source m (srcA d) s.testQuota s.tp
  second : Source m (srcC d s.B.length n) (fun _ => 0) s.jp

theorem base_eq : base s d = d+3+2*(3*s.B.length+n) := by
  unfold base descB srcC srcA; omega

theorem raw_eq : s.raw (base s d) = descB d s.B.length n+2*(3*s.B.length+n+3)+4*2^n := by
  unfold Plan.raw Plan.labelsAt Plan.next Plan.reserve base; omega

theorem beginKey_eval (h : Fixed s u m d)
    (dim : m 0 = n) (r : m 41 = ↑(133*2^n : Nat)) (l : m 40 = ↑(132*2^n : Nat))
    (key : m 43 = g.val) (bits : 2*n+7 ≤ W) (lo : 135*2^n ≤ d)
    (last : Addr H W (s.raw (base s d))) :
    ∃ t, Eval H W beginKey m t (22+(15*n+4+9)) ∧
      Params s u g t (srcA d) (srcC d s.B.length n) (base s d) ∧
      (∀ j, QuotaK.retained j → t j = m j) := by
  rw [raw_eq] at last
  have pos := Nat.two_pow_pos n
  obtain ⟨v,boot,z,one,two,M,G,size,a,c,b,save,ct,len,ptr,labels,raw,keep⟩ :=
    prologue_eval h.ptr h.maskVal h.num dim r l key lo (mask (s.D.D u)).isLt g.isLt last
  have far : Addr H W (135*2^n) := last.down (by unfold descB srcC srcA; omega)
  obtain ⟨w,run,K,fr⟩ := land_eval ((keep 0 (by decide)).trans dim) z one two M G
    (mask (s.D.D u)).isLt g.isLt bits (far.down (by omega))
  rw [← leftA_eq] at K
  obtain ⟨t,go,free,C,flag,other,A,D,bad,out⟩ :=
    decode_eval ((fr 2 (by decide) (by decide)).trans z)
      ((fr 3 (by decide) (by decide)).trans one)
      ((fr 4 (by decide) (by decide)).trans M)
      ((fr 5 (by decide) (by decide)).trans G) K
      ((fr 31 (by decide) (by decide)).trans size) far
  have same (j : Nat) (hj : j < 4 ∨ j = 8 ∨ j = 9 ∨ 20 < j ∧ j ≠ 22 ∧ (j < 36 ∨ 39 < j)) :=
    (out j (by omega) (by omega) (by omega) (by omega)).trans
      (fr j (by omega) (by omega))
  have labelEq : s.labelsAt (base s d) = descB d s.B.length n+2*(3*s.B.length+n+3) := by
    unfold Plan.labelsAt Plan.next Plan.reserve base; omega
  have nextEq : s.next (base s d) = descB d s.B.length n+(3*s.B.length+n+3) := by
    unfold Plan.next Plan.reserve base; omega
  refine ⟨_,boot.seq (run.seq go),⟨⟨free,C,
    (out 6 (by decide) (by decide) (by decide) (by decide)).trans K,
    (same _ (by decide)).trans a,flag,(same _ (by decide)).trans b,(same _ (by decide)).trans ct⟩,
    ?_,?_,(same _ (by decide)).trans c,?_,(same _ (by decide)).trans len,
    other,A,D,bad,(same _ (by decide)).trans save⟩,?_⟩
  · rw [raw_eq]
    exact (same _ (by decide)).trans raw
  · rw [labelEq]
    exact (same _ (by decide)).trans labels
  · rw [nextEq]
    exact (same _ (by decide)).trans ptr
  · intro j hj
    unfold QuotaK.retained at hj
    exact (same j (by omega)).trans (keep _ (by unfold openSafe; omega))

end MSSC.RAM.Flow.ShapeK
