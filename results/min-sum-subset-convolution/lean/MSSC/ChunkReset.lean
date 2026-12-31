import MSSC.ChunkMove

/-! Store a residual in the dense header word and recover the starting
cursor for the next block. The last block restores the original cap. -/
namespace MSSC.RAM.Flow.ChunkK
open PayK

variable {H W d q a M u L w r D G F cap : Nat} {m : Mem} (final : Bool)

def finish := Cmd.seq (.op (.sub 11 49 3))
  (.seq (.op (.load 11 11))
  (.seq (.op (.add 55 (if final then 55 else 11) 2))
  (.seq (.op (.literal 12 7))
  (.seq (.op (.sub 11 11 12))
        (.op (.store 11 27))))))

theorem finish_eval (zero : m 2 = 0) (one : m 3 = 1) (gross : m 27 = G)
    (base : m 49 = d) (limit : m 55 = cap) (start : m (d-1) = q)
    (src : Header m q a M u L w r D F) (lo : 135 ≤ q) (sep : q ≤ d-6)
    (last : Addr H W d) (fit : Data W (G : Int)) (dc : Data W (cap : Int)) :
    ∃ t, Eval H W (finish final) m t 6 ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 27 = G ∧
      t 55 = ↑(if final then cap else q : Nat) ∧ Header t q a M u L w r G F ∧
      (∀ j, QuotaK.retained j → j ≠ 55 → j ≠ q-7 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 55) : Addr H W j := last.down (by omega)
  have ptr := last.down (j:=d-1) (by omega)
  have header := last.down (j:=q-7) (by omega)
  have dq := (last.down (j:=q) (by omega)).data
  let s₁ := write m 11 (d-1 : Nat)
  let s₂ := write s₁ 11 q
  let s₃ := write s₂ 55 (if final then cap else q : Nat)
  let s₄ := write s₃ 12 7
  let s₅ := write s₄ 11 (q-7 : Nat)
  let t := write s₅ (q-7) G
  have e₁ := Eval.binary .sub (m:=m) (reg 11 (by decide)) (reg 49 (by decide))
    (reg 3 (by decide)) ptr.data (by simp [Bin.apply,base,one]; omega)
  have e₂ := Eval.load (m:=s₁) (reg 11 (by decide)) (reg 11 (by decide)) ptr dq
    (write_same ..) (by simp [s₁,write,show d-1 ≠ 11 by omega,start])
  have fitCursor : Data W (↑(if final then cap else q : Nat)) := by
    split
    · exact dc
    · exact dq
  have e₃ := Eval.binary .add (m:=s₂) (reg 55 (by decide))
    (reg (if final then 55 else 11) (by split <;> decide)) (reg 2 (by decide))
    fitCursor (by cases final <;> simp [Bin.apply,s₂,s₁,write,zero,limit])
  have e₄ : Eval H W (.op (.literal 12 7)) s₃ s₄ 1 :=
    .op (.literal (reg 12 (by decide)) (reg 7 (by decide)).data)
  have e₅ := Eval.binary .sub (m:=s₄) (reg 11 (by decide))
    (reg 11 (by decide)) (reg 12 (by decide)) header.data
    (by simp [Bin.apply,s₄,s₃,s₂,write]; omega)
  have e₆ := Eval.store (m:=s₅) (reg 11 (by decide)) (reg 27 (by decide)) header fit
    (write_same ..) (by simp [s₅,s₄,s₃,s₂,s₁,write,gross])
  have keep (j : Nat) (hj : j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 55 ∧ j ≠ q-7) : t j = m j := by
    obtain ⟨a,b,c,d⟩ := hj
    simp [t,s₅,s₄,s₃,s₂,s₁,write,a,b,c,d]
  refine ⟨t,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),
    (keep _ (by omega)).trans zero,(keep _ (by omega)).trans one,
    (keep _ (by omega)).trans gross,?_,?_,?_⟩
  · simp [t,s₅,s₄,s₃,write,show 55 ≠ q-7 by omega]
  · exact ⟨(keep _ (by omega)).trans src.start,(keep _ (by omega)).trans src.length,
      (keep _ (by omega)).trans src.out,(keep _ (by omega)).trans src.size,
      (keep _ (by omega)).trans src.digits,(keep _ (by omega)).trans src.labels,
      write_same ..,(keep _ (by omega)).trans src.field⟩
  · intro j hj h k
    unfold QuotaK.retained at hj
    exact keep j (by omega)

end MSSC.RAM.Flow.ChunkK
