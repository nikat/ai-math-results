import MSSC.ChunkStart

/-! Build the template after the masks. The labels and masks remain
available for the rest of the streamed correction. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering CellSumK

variable {n H W a u r : Nat} {m : Mem}

def prefixCmd := Cmd.seq PayKernelK.build (.seq toLabels (.seq (.op (.add 29 29 36)) payPrefix))

def prefixTime (n M L : Nat) := PayKernelK.buildCost n M + (3+(1+(17*L+2)))

theorem prefix_eval (D : MapSpec n) (ls : List (Join.Label n))
    (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (src : m 24 = a) (len : m 25 = ↑(2^D.bits : Nat)) (dst : m 27 = u)
    (radix : m 28 = ↑(2^n : Nat)) (size : m 30 = ls.length)
    (base : m 33 = a) (labels : m 34 = r)
    (masks : QuotaK.Tape m a (maskTable D)) (input : OrderK.PairsTape m r (labelPairs ls))
    (bits : 2*n+7 ≤ W) (lo : 80 ≤ a) (sep : a+2^D.bits+3*ls.length ≤ u)
    (past : u+2^n ≤ r) (last : Addr H W (r+2*ls.length)) :
    ∃ t, Eval H W prefixCmd m t (prefixTime n (2^D.bits) ls.length) ∧
      OrderK.Raw t (a+2^D.bits)
        (ls.map fun l => (cellIndex l,0,(↑(2^D.bits / D.kernel l.2 : Nat) : Int))) ∧
      (∀ j, QuotaK.retained j ∨ j = 2 ∨ j = 3 → j < a+2^D.bits ∨ r ≤ j → t j = m j) := by
  have pow := Nat.two_pow_pos n
  have pos := Nat.two_pow_pos D.bits
  have regs := last.down (j:=79) (by omega)
  have top := last.down (j:=u+2^n) (by omega)
  obtain ⟨x,build,table,hold⟩ := PayKernelK.build_eval D dim zero one two src len dst radix masks
    bits lo (by omega) top
  have prev (j : Nat) (hj : PayKernelK.kept j) (le : j < 80) := hold j hj (by omega)
  obtain ⟨y,load,read,out,ker,fr⟩ := toLabels_eval regs ((prev 2 (by decide) (by decide)).trans zero)
    ((prev 34 (by decide) (by decide)).trans labels) ((prev 33 (by decide) (by decide)).trans base)
    ((prev 25 (by decide) (by decide)).trans len) (last.down (by omega)).data
    (last.down (by omega)).data (last.down (by omega)).data
  let z := write y 29 (a+2^D.bits : Nat)
  have add := Eval.binary .add (m:=y) (regs.down (j:=29) (by decide)) (regs.down (j:=29) (by decide))
    (regs.down (j:=36) (by decide)) (last.down (j:=a+2^D.bits) (by omega)).data
    (by simp [Bin.apply,out,ker])
  have same (j : Nat) (hj : j ≠ 21 ∧ j ≠ 29 ∧ j ≠ 36) : z j = x j :=
    (write_other hj.2.1 _ _).trans (fr j hj)
  have pass (j : Nat) (hj : j < 4 ∨ j = 27 ∨ j = 28 ∨ j = 30) : z j = m j :=
    (same j (by omega)).trans (prev j (by unfold PayKernelK.kept; omega) (by omega))
  let pay := fun J : Index n => 2^D.bits / D.kernel J
  have price (J : Index n) : z (u+J.val) = pay J :=
    (same _ (by omega)).trans (table J)
  have fit (J : Index n) : Data W (pay J : Int) :=
    ScoreK.data_le (last.down (j:=2^D.bits) (by omega)).data (Nat.div_le_self ..)
  have tape : OrderK.PairsTape z r (labelPairs ls) := input.congr (fun j hj _ =>
    (same _ (by omega)).trans (hold _ (by unfold PayKernelK.kept; omega) (by omega)))
  obtain ⟨t,run,_,raw,keep⟩ := payPrefix_eval pay ls
    ((pass 0 (by decide)).trans dim) ((pass 2 (by decide)).trans zero)
    ((pass 3 (by decide)).trans one) ((write_other (by decide : 21 ≠ 29) _ _).trans read)
    ((pass 27 (by decide)).trans dst) ((pass 28 (by decide)).trans radix) (write_same ..)
    ((pass 30 (by decide)).trans size) tape price fit (by omega) (by omega) sep last top (by omega)
  refine ⟨_,build.seq (load.seq (add.seq run)),raw,?_⟩
  intro j hj off
  unfold QuotaK.retained at hj
  exact (keep j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
    ((same j (by omega)).trans (hold j (by unfold PayKernelK.kept; omega) (by omega)))

end MSSC.RAM.Flow.ChunkK
