import MSSC.RadixLayout

/-! Preserve the record pointer and the table length produced by the
refinement setup. The first scaled input starts at 130 times the length.
The other three arrays follow consecutively. -/
namespace MSSC.RAM.Flow.Radix

def initPointers : Cmd :=
  .seq Refine.seed
  (.seq (.op (.add 38 4 2))
  (.seq (.op (.add 40 5 2))
  (.seq (.op (.literal 25 3))
  (.seq (.op (.literal 41 130))
  (.seq (.op (.mul 41 41 38))
  (.seq (.op (.add 42 41 38))
  (.seq (.op (.add 43 42 38))
        (.op (.add 44 43 38)))))))))

theorem initPointers_eval {n H W : Nat} {m : Mem}
    (sz : m 0 = n) (high : 256*2^n ≤ H) (bits : n+10 ≤ W) :
    ∃ t l, l ≤ 4*n+28 ∧ Eval H W initPointers m t l ∧ Pointers n t ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 25 = 3 ∧
      (∀ j, j < 2 ∨ j = 8 ∨ j = 9 ∨ 64 ≤ j → t j = m j) := by
  obtain ⟨s,l,cost,ev,z,o,len,tape,_,_,keep⟩ := Refine.seed_eval sz high bits
  have last := last_addr n high bits
  have pos := Nat.two_pow_pos n
  have room : 130 ≤ Scale.start n := by unfold Scale.start Pack.base; omega
  have span : Scale.start n + 2^n + 2^n = work n := by unfold work; omega
  have length : Addr H W (2^n) := last.down (by omega)
  have recs : Addr H W (recordAddr n 0) := Refine.end_addr n high bits |>.down
    (by unfold recordAddr; omega)
  have a : Addr H W (Scale.start n) := last.down (by omega)
  have b : Addr H W (Scale.start n+2^n) := last.down (by omega)
  have c : Addr H W (work n) := last.down (by omega)
  have d : Addr H W (work n+2^n) := last.down (by omega)
  have reg (i : Nat) (hi : i ≤ 130) : Addr H W i := a.down (Nat.le_trans hi room)
  let s₁ := write s 38 ((2^n : Nat) : Int)
  let s₂ := write s₁ 40 (recordAddr n 0)
  let s₃ := write s₂ 25 3
  let s₄ := write s₃ 41 130
  let s₅ := write s₄ 41 (Scale.start n)
  let s₆ := write s₅ 42 ((Scale.start n+2^n : Nat) : Int)
  let s₇ := write s₆ 43 (work n)
  have e₁ := Eval.binary .add (m:=s) (reg 38 (by decide)) (reg 4 (by decide))
    (reg 2 (by decide)) length.data (by simp [Bin.apply,len,z])
  have e₂ := Eval.binary .add (m:=s₁) (reg 40 (by decide)) (reg 5 (by decide))
    (reg 2 (by decide)) recs.data (by simp [Bin.apply,s₁,write,tape,z])
  have e₃ : Eval H W (.op (.literal 25 3)) s₂ s₃ 1 :=
    .op (.literal (reg 25 (by decide)) (reg 3 (by decide)).data)
  have e₄ : Eval H W (.op (.literal 41 130)) s₃ s₄ 1 :=
    .op (.literal (reg 41 (by decide)) (reg 130 (by decide)).data)
  have e₅ := Eval.binary .mul (m:=s₄) (reg 41 (by decide)) (reg 41 (by decide))
    (reg 38 (by decide)) a.data (by
      simp [Bin.apply,s₄,s₃,s₂,s₁,write,Scale.start,Pack.base]
      omega)
  have e₆ := Eval.binary .add (m:=s₅) (reg 42 (by decide)) (reg 41 (by decide))
    (reg 38 (by decide)) b.data (by simp [Bin.apply,s₅,s₄,s₃,s₂,s₁,write])
  have e₇ := Eval.binary .add (m:=s₆) (reg 43 (by decide)) (reg 42 (by decide))
    (reg 38 (by decide)) c.data (by simp [Bin.apply,s₆,s₅,s₄,s₃,s₂,s₁,write,← span])
  have e₈ := Eval.binary .add (m:=s₇) (reg 44 (by decide)) (reg 43 (by decide))
    (reg 38 (by decide)) d.data (by simp [Bin.apply,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write])
  refine ⟨_,_,by omega,ev.seq (e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈))))))),
    ⟨?_,?_,?_,?_,?_,write_same ..⟩,?_,?_,?_,?_⟩
  · simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write]
  · simp [s₇,s₆,s₅,s₄,s₃,s₂,write]
  · simp [s₇,s₆,s₅,write]
  · simp [s₇,s₆,write]
  · simp [s₇,write]
  · simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,z]
  · simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,o]
  · simp [s₇,s₆,s₅,s₄,s₃,write]
  · intro j hj
    simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,show j ≠ 25 by omega,show j ≠ 38 by omega,
      show j ≠ 40 by omega,show j ≠ 41 by omega,show j ≠ 42 by omega,show j ≠ 43 by omega,
      show j ≠ 44 by omega,keep j hj]

end MSSC.RAM.Flow.Radix
