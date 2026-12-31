import MSSC.FlowStep

/-! Restore the genuine capacity after the moving reader has used
register 55 for its own capacity. -/
namespace MSSC.RAM.Flow.ScoreK

variable {d G H W : Nat} {m : Mem}

def reload : Cmd :=
  .seq (.op (.literal 11 6))
  (.seq (.op (.sub 11 49 11)) (.op (.load 55 11)))

theorem reload_eval (base : m 49 = d) (cap : m (d-6) = G)
    (lo : 100 ≤ d) (far : Addr H W d) (fit : Data W (G : Int)) :
    ∃ t, Eval H W reload m t 3 ∧ t 55 = G ∧
      (∀ j, j ≠ 11 → j ≠ 55 → t j = m j) := by
  have reg (i : Nat) (hi : i ≤ 55) : Addr H W i := far.down (by omega)
  have r₁₁ := reg 11 (by decide)
  have ptr := far.down (j:=d-6) (by omega)
  let s := write m 11 6
  let v := write s 11 (d-6 : Nat)
  have e₁ : Eval H W (.op (.literal 11 6)) m s 1 :=
    .op (.literal r₁₁ (reg 6 (by decide)).data)
  have e₂ := Eval.binary .sub (m:=s) r₁₁ (reg 49 (by decide)) r₁₁ ptr.data
    (by simp [Bin.apply,s,write,base] <;> omega)
  have e₃ := Eval.load (m:=v) (reg 55 (by decide)) r₁₁ ptr fit (write_same ..)
    (by simp [v,s,write,show d-6 ≠ 11 by omega,cap])
  refine ⟨_,e₁.seq (e₂.seq e₃),write_same ..,?_⟩
  intro j a b
  simp [v,s,write,a,b]

end MSSC.RAM.Flow.ScoreK
