import MSSC.FlowProgram

/-! A common resource envelope for sequential fragments. -/
namespace MSSC.RAM.Flow
variable {H W H' W' i k : Nat} {x : Int} {m t : Mem} {op : Op} {c : Cmd}

theorem Addr.mono (a : Addr H W i) (hi : H ≤ H') (wi : W ≤ W') : Addr H' W' i :=
  ⟨Nat.le_trans a.high hi,Nat.le_trans a.width wi⟩

theorem Data.mono (a : Data W x) (wi : W ≤ W') : Data W' x := Nat.le_trans a wi

theorem Single.mono (a : Single H W op m t) (hi : H ≤ H') (wi : W ≤ W') :
    Single H' W' op m t := by
  cases a with
  | literal d v => exact .literal (d.mono hi wi) (v.mono wi)
  | binary b d i j v => exact .binary b (d.mono hi wi) (i.mono hi wi) (j.mono hi wi) (v.mono wi)
  | load d r p v => exact .load (d.mono hi wi) (r.mono hi wi) (p.mono hi wi) (v.mono wi)
  | store r s p v => exact .store (r.mono hi wi) (s.mono hi wi) (p.mono hi wi) (v.mono wi)

theorem Eval.mono (a : Eval H W c m t k) (hi : H ≤ H') (wi : W ≤ W') :
    Eval H' W' c m t k := by
  induction a with
  | skip => exact .skip _
  | op action => exact .op (action.mono hi wi)
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | thenPos r yes _ b ok ih => exact .thenPos (r.mono hi wi) yes ih (b.mono hi wi) ok
  | elseNonpos r no _ ih => exact .elseNonpos (r.mono hi wi) no ih
  | done r no => exact .done (r.mono hi wi) no
  | again r yes _ b ok _ ih₁ ih₂ =>
    exact .again (r.mono hi wi) yes ih₁ (b.mono hi wi) ok ih₂

end MSSC.RAM.Flow
