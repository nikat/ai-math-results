import MSSC.ShapeBit
import MSSC.ShapeState
import MSSC.ShapePush

/-! A single weight is read from the source. It enters the compact
tape exactly when the corresponding free bit is set. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota

variable {n H W a b r x y N : Nat} {m t : Mem} {F C D : Index n}
  {is : List (Fin n)}

def step := Cmd.seq (.op (.load 11 21)) (.seq three push)

theorem step_eval (i : Fin n) (h : StateAt m a b (r+1) x y F C D)
    (read : m a = ↑(2^i.val : Nat)) (bits : 2*n+7 ≤ W)
    (lo : 80 ≤ a) (hi : 80 ≤ b) (last : Addr H W (a+1)) (far : Addr H W (b+1))
    (dx : Addr H W (x+1)) (dy : Addr H W (y+1)) (dr : Addr H W r) :
    ∃ t, Eval H W step m t (18+3*(bitsOf F i).toNat) ∧
      StateAt t (a+1) (b+(bitsOf F i).toNat) r
        (x+(bitsOf C i).toNat) (y+(bitsOf D i).toNat) F C D ∧
      (bitsOf F i = true → t b = ↑(2^i.val : Nat)) ∧ Frame b (bitsOf F i).toNat m t := by
  obtain ⟨s,ev,weight,save⟩ := load_eval i h.src read lo (last.down (by omega)) bits
  obtain ⟨u,run,f,c,d,keep⟩ := three_eval ((save _ (by decide)).trans h.two) weight
    ((save _ (by decide)).trans h.free) ((save _ (by decide)).trans h.base)
    ((save _ (by decide)).trans h.extra) (Nat.le_of_lt F.isLt) (Nat.le_of_lt C.isLt)
    (Nat.le_of_lt D.isLt) bits (last.down (by omega))
  have same (j : Nat) (hj : j < 11 ∨ 16 < j) :=
    (keep j (by omega)).trans (save j (by omega))
  have data : Data W (↑(2^i.val : Nat)) :=
    Nat.le_trans (Kron.width_of_pow (m:=n)
      (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt i.isLt))) (by omega)
  obtain ⟨t,go,dst,cx,cy,rem,src,out,frame⟩ := push_exact
    ((same _ (by decide)).trans h.zero) ((same _ (by decide)).trans h.one)
    ((keep _ (by decide)).trans weight) f c d ((same _ (by decide)).trans h.dst)
    ((same _ (by decide)).trans h.count) ((same _ (by decide)).trans h.check)
    ((same _ (by decide)).trans h.left) ((same _ (by decide)).trans h.src)
    hi far data last dx dy dr
  have stable : Frame b (bitsOf F i).toNat m t := by
    intro j hj away
    apply Eq.trans (frame j (by omega) ?_) (same _ (by omega))
    intro on
    change bitsOf F i = true at on
    rw [on] at away
    simp at away
    omega
  have low (j : Nat) (hj : j < 11) := stable j (.inl hj) (by omega)
  rw [show 18+3*(bitsOf F i).toNat = 1+(12+(5+3*(bitsOf F i).toNat)) by omega]
  exact ⟨t,ev.seq (run.seq go),⟨(low _ (by decide)).trans h.zero,(low _ (by decide)).trans h.one,
    (low _ (by decide)).trans h.two,(low _ (by decide)).trans h.free,
    (low _ (by decide)).trans h.base,(low _ (by decide)).trans h.extra,dst,cx,cy,rem,src⟩,out,stable⟩

end MSSC.RAM.Flow.ShapeK
