import MSSC.SweepCore

/-! The remaining batch count indexes a directory of thirteen-word
entries. Its base is stored immediately below the saved directory pointer. -/
namespace MSSC.RAM.Flow.GridK

variable {H W x b r : Nat} {m : Mem}

def lookup : Cmd :=
  .seq (.op (.literal 11 10))
  (.seq (.op (.sub 11 49 11))
  (.seq (.op (.load 22 11))
  (.seq (.op (.literal 11 8))
  (.seq (.op (.sub 11 49 11))
  (.seq (.op (.load 12 11))
  (.seq (.op (.literal 11 13))
  (.seq (.op (.mul 12 11 12))
        (.op (.add 22 22 12)))))))))

theorem lookup_eval (ptr : m 49 = x) (base : m (x-10) = b) (rem : m (x-8) = r)
    (lo : 90 ≤ x) (last : Addr H W x) (far : Addr H W (b+13*r)) :
    ∃ t, Eval H W lookup m t 9 ∧ t 22 = ↑(b+13*r : Nat) ∧
      (∀ i, i < 11 ∨ 22 < i → t i = m i) := by
  have reg (i : Nat) (hi : i ≤ 49) : Addr H W i := last.down (by omega)
  have r₁₁ := reg 11 (by decide)
  have r₁₂ := reg 12 (by decide)
  have r₂₂ := reg 22 (by decide)
  have r₄₉ := reg 49 (by decide)
  have dir := last.down (j:=x-10) (by omega)
  have count := last.down (j:=x-8) (by omega)
  let s₁ := write m 11 10
  let s₂ := write s₁ 11 (x-10 : Nat)
  let s₃ := write s₂ 22 b
  let s₄ := write s₃ 11 8
  let s₅ := write s₄ 11 (x-8 : Nat)
  let s₆ := write s₅ 12 r
  let s₇ := write s₆ 11 13
  let s₈ := write s₇ 12 (13*r : Nat)
  have e₁ : Eval H W (.op (.literal 11 10)) m s₁ 1 :=
    .op (.literal r₁₁ (reg 10 (by decide)).data)
  have e₂ := Eval.binary .sub (m:=s₁) r₁₁ r₄₉ r₁₁ dir.data
    (by simp [Bin.apply,s₁,write,ptr]; omega)
  have e₃ := Eval.load (m:=s₂) r₂₂ r₁₁ dir (far.down (j:=b) (by omega)).data
    (write_same ..) (by simp [s₂,s₁,write,show x-10 ≠ 11 by omega,base])
  have e₄ : Eval H W (.op (.literal 11 8)) s₃ s₄ 1 :=
    .op (.literal r₁₁ (reg 8 (by decide)).data)
  have e₅ := Eval.binary .sub (m:=s₄) r₁₁ r₄₉ r₁₁ count.data
    (by simp [Bin.apply,s₄,s₃,s₂,s₁,write,ptr]; omega)
  have e₆ := Eval.load (m:=s₅) r₁₂ r₁₁ count (far.down (j:=r) (by omega)).data
    (write_same ..) (by simp [s₅,s₄,s₃,s₂,s₁,write,show x-8 ≠ 11 by omega,
      show x-8 ≠ 22 by omega,rem])
  have e₇ : Eval H W (.op (.literal 11 13)) s₆ s₇ 1 :=
    .op (.literal r₁₁ (reg 13 (by decide)).data)
  have e₈ := Eval.binary .mul (m:=s₇) r₁₂ r₁₁ r₁₂ (far.down (j:=13*r) (by omega)).data
    (by simp [Bin.apply,s₇,s₆,write])
  have e₉ := Eval.binary .add (m:=s₈) r₂₂ r₂₂ r₁₂ far.data
    (by simp [Bin.apply,s₈,s₇,s₆,s₅,s₄,s₃,write])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq e₉))))))),
    write_same ..,?_⟩
  intro i hi
  simp [s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,show i ≠ 11 by omega,show i ≠ 12 by omega,
    show i ≠ 22 by omega]

end MSSC.RAM.Flow.GridK
