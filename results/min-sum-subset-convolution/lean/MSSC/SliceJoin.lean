import MSSC.SliceMul
import MSSC.SlicePower

/-! Multiply the two transformed arrays in place. The saved left
buffer pair becomes the input pair for the output transform. -/
namespace MSSC.RAM.Flow.SliceK

def join : Cmd :=
  .seq (.op (.add 10 31 2))
  (.seq (.op (.add 11 20 2))
  (.seq (.op (.add 12 22 2))
  (.seq pointwise
  (.seq (.op (.add 20 31 2)) (.op (.add 21 32 2))))))

theorem join_eval {s d x R N H W u v : Nat} {m : Mem} {f g : Nat → Int}
    (zero : m 2 = 0) (one : m 3 = 1) (lhs : m 31 = s) (spare : m 32 = d)
    (rhs : m 20 = x) (len : m 22 = N)
    (buffers : Buffers H W s d R) (across : Buffers H W s x R) (size : N ≤ R)
    (left : Tape s N f m) (right : Tape x N g m)
    (hf : ∀ i, i < N → (f i).natAbs ≤ 2^u) (hg : ∀ i, i < N → (g i).natAbs ≤ 2^v)
    (bits : u+v+2 ≤ W) :
    ∃ t, Eval H W join m t (9*N+6) ∧ Tape s N (fun j => f j*g j) t ∧
      t 20 = s ∧ t 21 = d ∧ (∀ j, j < 10 ∨ 21 < j → j < s ∨ s+N ≤ j → t j = m j) := by
  have lo := buffers.src
  have hi := across.dst
  have sep := across.sep
  have reg (i : Nat) (le : i ≤ 32) : Addr H W i := buffers.last.down (by omega)
  have src : Addr H W s := buffers.last.down (by omega)
  have dst : Addr H W d := buffers.far.down (by omega)
  have other : Addr H W x := across.far.down (by omega)
  have cnt : Addr H W N := buffers.last.down (by omega)
  let m₁ := write m 10 s
  let m₂ := write m₁ 11 x
  let m₃ := write m₂ 12 N
  have e₁ := Eval.binary .add (m:=m) (reg 10 (by decide)) (reg 31 (by decide))
    (reg 2 (by decide)) src.data (by simp [Bin.apply, lhs, zero])
  have e₂ := Eval.binary .add (m:=m₁) (reg 11 (by decide)) (reg 20 (by decide))
    (reg 2 (by decide)) other.data (by simp [Bin.apply, m₁, write, rhs, zero])
  have e₃ := Eval.binary .add (m:=m₂) (reg 12 (by decide)) (reg 22 (by decide))
    (reg 2 (by decide)) cnt.data (by simp [Bin.apply, m₂, m₁, write, len, zero])
  have saved (j : Nat) (safe : j < 10 ∨ 12 < j) : m₃ j = m j := by
    unfold m₃ m₂ m₁
    rw [write_other (show j ≠ 12 by omega), write_other (show j ≠ 11 by omega),
      write_other (show j ≠ 10 by omega)]
  obtain ⟨a, step, tape, frame⟩ := pointwise_eval (m:=m₃)
    ((saved 2 (by decide)).trans zero) ((saved 3 (by decide)).trans one)
    (s:=s) (d:=x) (N:=N) (by simp [m₃, m₂, m₁, write]) (by simp [m₃, m₂, write])
    (write_same ..) lo hi (by omega) (buffers.last.down (by omega))
    (across.far.down (by omega))
    (fun i lt => (saved _ (by omega)).trans (left i lt))
    (fun i lt => (saved _ (by omega)).trans (right i lt)) hf hg bits
  have same (j : Nat) (safe : j < 10 ∨ 15 < j) (out : j < s ∨ s+N ≤ j) : a j = m j :=
    (frame j safe out).trans (saved j (by omega))
  have e₄ := Eval.binary .add (m:=a) (reg 20 (by decide)) (reg 31 (by decide))
    (reg 2 (by decide)) src.data (by
      simp [Bin.apply, same 31 (by decide) (by omega), same 2 (by decide) (by omega), lhs, zero])
  have e₅ := Eval.binary .add (m:=write a 20 s) (reg 21 (by decide)) (reg 32 (by decide))
    (reg 2 (by decide)) dst.data (by
      simp [Bin.apply, write, same 32 (by decide) (by omega), same 2 (by decide) (by omega),
        spare, zero])
  rw [show 9*N+6 = 1+(1+(1+(9*N+1+(1+1)))) by omega]
  refine ⟨_, e₁.seq (e₂.seq (e₃.seq (step.seq (e₄.seq e₅)))), ?_,
    by simp [write], write_same .., ?_⟩
  · intro i lt
    rw [write_other (show s+i ≠ 21 by omega), write_other (show s+i ≠ 20 by omega)]
    exact tape i lt
  · intro j safe out
    rw [write_other (show j ≠ 21 by omega), write_other (show j ≠ 20 by omega)]
    exact same j (by omega) out

end MSSC.RAM.Flow.SliceK
