import WinCheck
namespace Grundy.Pack
open Lean Elab Command
set_option maxHeartbeats 0
theorem combine (f : Nat → Bool) (s n m : Nat)
    (ha : batch f s n = true) (hb : batch f (s+n) m = true) :
    batch f s (n+m) = true := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    rw [batch,Bool.and_eq_true] at hb
    rw [Nat.add_succ,batch, ← Nat.add_assoc, hb.1, ih hb.2]
    rfl

-- The command only constructs an equality proposition and the term Eq.refl true.
-- addDecl invokes the kernel to check definitional equality.
elab "prove_batches " name:ident " using " f:term " from " start:num " to " stop:num " step " step:num : command => do
  let fn ← liftTermElabM do
    let e ← Term.elabTerm f (some (← mkArrow (mkConst ``Nat) (mkConst ``Bool)))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let s := start.getNat
  let count := stop.getNat
  let stride := step.getNat
  if stride == 0 then throwError "zero stride"
  let preName := (← getCurrNamespace) ++ name.getId
  let mut acc := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  for k in [0:(count-s+stride-1)/stride] do
    let i := s+k*stride
    let n := min stride (count-i)
    let lhs := mkApp3 (mkConst ``batch) fn (mkNatLit i) (mkNatLit n)
    let tp := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) lhs (mkConst ``Bool.true)
    let v := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
    liftCoreM do
      addDecl (.thmDecl { name := preName.appendIndexAfter i, type := tp, value := v, levelParams := [] })
    acc := mkApp6 (mkConst ``combine) fn (mkNatLit s) (mkNatLit (i-s)) (mkNatLit n)
      acc (mkConst (preName.appendIndexAfter i))
  let lhs := mkApp3 (mkConst ``batch) fn (mkNatLit s) (mkNatLit (count-s))
  let tp := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) lhs (mkConst ``Bool.true)
  liftCoreM do
    addDecl (.thmDecl {name := preName, type := tp, value := acc, levelParams := []})
def corners (l : Nat) (t : Tree) : Bool :=
  sampleAt l t (2*l-4) 0 (l+1+10) (l+10) == 1 &&
  sampleAt l t (2*l-4) 0 (3*l+1+10) (l+2+10) == 3 &&
  sampleAt l t (2*l-2) 2 (2*l+10) 11 == 2 &&
  sampleAt l t (2*l-2) 2 (4*l+2+10) (2*l+3+10) == 3

end Grundy.Pack
