import MSSC.FlowStep

/-! Restore the directory pointer saved below the counter and spill slots. -/
namespace MSSC.RAM.Flow.SweepK

variable {x d H W : Nat} {m : Mem}

def leave : Cmd :=
  .seq (.op (.literal 11 9)) (.seq (.op (.sub 11 49 11)) (.op (.load 49 11)))

theorem leave_eval (ptr : m 49 = x) (save : m (x-9) = d) (lo : 89 ≤ x)
    (sep : d ≤ x) (last : Addr H W x) :
    ∃ t, Eval H W leave m t 3 ∧ t 49 = d ∧ (∀ j, j ≠ 11 → j ≠ 49 → t j = m j) := by
  have cur := last.down (j:=11) (by omega)
  have dir := last.down (j:=49) (by omega)
  have slot := last.down (j:=x-9) (by omega)
  let u := write m 11 9
  let v := write u 11 (x-9 : Nat)
  have e₁ : Eval H W (.op (.literal 11 9)) m u 1 :=
    .op (.literal cur (last.down (j:=9) (by omega)).data)
  have e₂ := Eval.binary .sub (m:=u) cur dir cur slot.data
    (by simp [u,write,Bin.apply,ptr]; omega)
  have e₃ := Eval.load (m:=v) dir cur slot (last.down sep).data (write_same ..)
    (by simp [v,u,write,show x-9 ≠ 11 by omega,save])
  refine ⟨_,e₁.seq (e₂.seq e₃),write_same ..,?_⟩
  intro j ne neq
  simp [v,u,write,ne,neq]

end MSSC.RAM.Flow.SweepK
