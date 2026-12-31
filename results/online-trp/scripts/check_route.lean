import Lean
import OnlineTRP

/-! Verify the compiled proof dependencies and the bounds printed in Section 5. -/
open Lean OnlineTRP OnlineTRP.Certificate

run_cmd do
  let edges := [
    (``online_competitive, [``metric_competitive]),
    (``metric_competitive, [``hasCutLaws]),
    (``hasCutLaws, [``laws_of_good, ``polynomial, ``Tail.mass]),
    (``polynomial, [``appendCurve, ``Tail.steps, ``Tail.debt_bound]),
    (``Tail.debt_bound, [``Tail.L_eq, ``Tail.coeffs]),
    (``laws_of_good, [``discretize])]
  for (src, targets) in edges do
    let info ← getConstInfo src
    let deps := info.getUsedConstantsAsSet
    for target in targets do
      unless deps.contains target do
        throwError "{src} does not reference {target}"
    logInfo m!"{src} uses {targets}."
  for root in [``online_competitive, ``hasCutLaws] do
    let axioms ← collectAxioms root
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms of {root} in {axioms}"
    logInfo m!"{root} depends on {axioms}."

/- Check the shorter unsplit logarithm comparison used in the paper. -/
example : Real.exp (52914951689/100000000000) ≤ z₀/cut ∧
    q/cut ≤ Real.exp (31868071405/100000000000) := by
  constructor
  · refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (n := 12) (by decide)) ?_
    norm_num [z₀, cut, Finset.sum_range_succ, Nat.factorial]
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 12)
    norm_num [q, cut, Finset.sum_range_succ, Nat.factorial]

example : K = 33768656/10000000 ∧ X z₀ = 1/2 ∧ X 1 < s ∧ q < z₀ ∧ Tail.rate*Tail.d < 1/40 ∧
    38/100000000000 < B*cut-1-361850915113/1000000000000 ∧
    (B-V)*(2*q*(721/1000)-871/1000) ≤ B*(27/100) := by
  norm_num [K,X,z₀,s,q,cut,Tail.rate,Tail.d,B,V]

open OnlineTRP.Certificate.Tail in
example : 620/1000 < κ ∧ κ < 621/1000 ∧ 910/1000 < p ∧ p < 911/1000 ∧
    314/100 < r ∧ r < 315/100 ∧ 218/100 < t ∧ t < 219/100 ∧
    (911/1000 : ℝ)+(315/100)*d+(219/100)*d^2 < 1 := by
  norm_num [κ,p,r,t,β,γ,δ,rate,a,d,z₀,B,V,s]
