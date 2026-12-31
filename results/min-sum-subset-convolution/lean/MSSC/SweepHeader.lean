import MSSC.SweepState

/-! Locate a job directory through the table at d-3, and read the
length word immediately preceding its payload. -/
namespace MSSC.RAM.Flow.SweepK

variable {H W d b j a r : Nat} {m : Mem}

def locate (j : Nat) : Cmd :=
  .seq (.op (.literal 11 3))
  (.seq (.op (.sub 11 49 11))
  (.seq (.op (.load 11 11))
  (.seq (.op (.literal 12 j))
  (.seq (.op (.add 11 11 12))
  (.seq (.op (.load 11 11))
  (.seq (.op (.sub 12 11 3)) (.op (.load 12 12))))))))

theorem locate_eval (ptr : m 49 = d) (table : m (d-3) = b) (index : m (b+j) = a)
    (num : m (a-1) = r) (one : m 3 = 1) (lo : 100 ≤ d) (mid : d ≤ b)
    (sep : b+j < a-1) (last : Addr H W a) (fit : Data W (r : Int)) :
    ∃ t, Eval H W (locate j) m t 8 ∧ t 11 = a ∧ t 12 = r ∧
      ∀ l, l ≠ 11 → l ≠ 12 → t l = m l := by
  have reg (i : Nat) (hi : i ≤ 49) : Addr H W i := last.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₁ := reg 11 (by decide)
  have r₁₂ := reg 12 (by decide)
  have dir := last.down (j:=d-3) (by omega)
  have slot := last.down (j:=b+j) (by omega)
  have count := last.down (j:=a-1) (by omega)
  let s₁ := write m 11 3
  let s₂ := write s₁ 11 (d-3 : Nat)
  let s₃ := write s₂ 11 b
  let s₄ := write s₃ 12 j
  let s₅ := write s₄ 11 (b+j : Nat)
  let s₆ := write s₅ 11 a
  let s₇ := write s₆ 12 (a-1 : Nat)
  have e₁ : Eval H W (.op (.literal 11 3)) m s₁ 1 :=
    .op (.literal r₁₁ r₃.data)
  have e₂ := Eval.binary .sub (m:=s₁) r₁₁ (reg 49 (by decide)) r₁₁ dir.data
    (by simp [Bin.apply,s₁,write,ptr] <;> omega)
  have e₃ := Eval.load (m:=s₂) r₁₁ r₁₁ dir (last.down (j:=b) (by omega)).data
    (write_same ..) (by simp [s₂,s₁,write,show d-3 ≠ 11 by omega,table])
  have e₄ : Eval H W (.op (.literal 12 j)) s₃ s₄ 1 :=
    .op (.literal r₁₂ (last.down (j:=j) (by omega)).data)
  have e₅ := Eval.binary .add (m:=s₄) r₁₁ r₁₁ r₁₂ slot.data
    (by simp [Bin.apply,s₄,s₃,write])
  have keep (l : Nat) (ne : l ≠ 11) (neq : l ≠ 12) : s₅ l = m l := by
    simp [s₅,s₄,s₃,s₂,s₁,write,ne,neq]
  have e₆ := Eval.load (m:=s₅) r₁₁ r₁₁ slot last.data (write_same ..)
    ((keep _ (by omega) (by omega)).trans index)
  have e₇ := Eval.binary .sub (m:=s₆) r₁₂ r₁₁ r₃ count.data
    (by simp [Bin.apply,s₆,write,keep 3 (by decide) (by decide),one] <;> omega)
  have frame (l : Nat) (ne : l ≠ 11) (neq : l ≠ 12) : s₇ l = m l := by
    simp [s₇,s₆,write,ne,neq,keep l ne neq]
  have e₈ := Eval.load (m:=s₇) r₁₂ r₁₂ count fit (write_same ..)
    ((frame _ (by omega) (by omega)).trans num)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))),
    ?_,write_same ..,fun l ne neq => (write_other neq _ _).trans (frame l ne neq)⟩
  simp [s₇,s₆,write]

end MSSC.RAM.Flow.SweepK
