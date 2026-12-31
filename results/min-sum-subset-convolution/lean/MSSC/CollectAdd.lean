import MSSC.DonorCore

/-! Add one weighted dense count at the destination named by register 18.
Nonnegativity makes the final word bound sufficient for all writes. -/
namespace MSSC.RAM.Flow.CollectK

variable {H W weight dst count old : Nat} {m : Mem}

def add : Cmd :=
  .seq (.op (.load 11 18))
  (.seq (.op (.mul 12 17 19))
  (.seq (.op (.add 13 11 12))
        (.op (.store 18 13))))

theorem add_eval (factor : m 17 = weight) (ptr : m 18 = dst) (num : m 19 = count)
    (acc : m dst = old) (last : Addr H W dst) (lo : 80 ≤ dst)
    (total : Data W ↑(old+weight*count : Nat)) :
    ∃ t, Eval H W add m t 4 ∧ t dst = ↑(old+weight*count : Nat) ∧
      (∀ j, (j < 11 ∨ 14 < j) → j ≠ dst → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 19) : Addr H W j := last.down (by omega)
  let u := write m 11 old
  let v := write u 12 (weight*count : Nat)
  let w := write v 13 (old+weight*count : Nat)
  have read := Eval.load (reg 11 (by decide)) (reg 18 (by decide)) last
    (ScoreK.data_le total (Nat.le_add_right ..)) ptr acc
  have product := Eval.binary .mul (m:=u) (reg 12 (by decide))
    (reg 17 (by decide)) (reg 19 (by decide)) (ScoreK.data_le total (Nat.le_add_left ..))
    (by simp [Bin.apply,u,write,factor,num])
  have sum := Eval.binary .add (m:=v) (reg 13 (by decide)) (reg 11 (by decide))
    (reg 12 (by decide)) total (by simp [Bin.apply,v,u,write])
  have out := Eval.store (m:=w) (reg 18 (by decide)) (reg 13 (by decide)) last total
    (by simp [w,v,u,write,ptr]) (write_same ..)
  refine ⟨_,read.seq (product.seq (sum.seq out)),write_same ..,?_⟩
  intro j hj ne
  simp [w,v,u,write,ne,show j ≠ 11 by omega,show j ≠ 12 by omega,show j ≠ 13 by omega]

end MSSC.RAM.Flow.CollectK
