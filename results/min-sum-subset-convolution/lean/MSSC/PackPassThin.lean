import MSSC.PackPassInput
import MSSC.PackTrialBound

/-! A uniform bound for every round, independent of the current flags.
The selected filter can only discard summands. A retained summand has
one kernel factor, a binary gate and three input weights. -/
namespace MSSC.Edition2.Dense.Pass
open Block Contraction

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {w : I → Pass p} {T R : I → Nat}

theorem Input.term_width (h : Input S w T R) (live : ∀ i, (w i).Flag) (l : Leg) :
    Thin S.n (fun i => (w i).term (live i) l) := by
  obtain ⟨x,X,hx⟩ := source_width (X:=fun i => (w i).X) h.X h.pat.masks
  obtain ⟨y,Y,hy⟩ := source_width (X:=fun i => (w i).Y) h.Y h.pat.masks
  obtain ⟨z,Z,hz⟩ := source_width (X:=fun i => (w i).Z) h.Z h.pat.masks
  have cells := h.cells.log_poly.add (Poly.const _ 1)
  have cuts := h.cuts.log_poly.add (Poly.const _ 1)
  have mass := (Z.add (Poly.const _ 0)).add (X.add Y)
  refine ⟨_,cells.add (cuts.add (h.pat.T.add mass)),?_⟩
  intro i j
  apply total_bound (Nat.le_refl _)
  intro c
  apply total_bound (Nat.le_refl _)
  intro u
  split
  · have mult : (↑((w i).v.multiplicity c) : Int).natAbs ≤ 2^(w i).v.t :=
      (w i).v.multiplicity_le c
    have gate : ((w i).gate (live i) c.val).natAbs ≤ 2^0 := by
      rw [Pass.gate,dite_eq_left c.isLt]
      split <;> decide
    exact product_bound mult (product_bound (product_bound (hz i _ ((w i).v.T_lt c)) gate)
      (product_bound (hx i _ ((w i).v.A_lt c u)) (hy i _ ((w i).v.B_lt c u))))
  · exact Nat.zero_le _

end MSSC.Edition2.Dense.Pass
