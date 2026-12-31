import MSSC.PackDispatchCost
import MSSC.PackRoundReads

/-! The size of the reusable interval and the common clock are
computable from the input size alone, in polynomial bit width. -/
namespace MSSC.Edition2.Profile
noncomputable section
variable {I : Type} {S : Scope I} {n : I → ℕ}

theorem read_budget (a d : ℕ) (N : Reads S n) (bound : Poly S.n n) :
    Reads S (fun i => budget a d (n i)) := by
  have e : Reads S (fun i => exponent a (n i)) :=
    (((Reads.const _ a).mul N).div (.const _ rateUnit)).add (N.div (.const _ (2*rateUnit)))
  have p : Poly S.n (fun i => exponent a (n i)) :=
    ((((Poly.const S.n a).mul bound).add bound).le fun _ =>
      Nat.add_le_add (Nat.div_le_self ..) (Nat.div_le_self ..))
  exact ((N.add (.const _ 2)).power (.const _ d) (.const _ d)).mul
    ((Reads.const _ 2).power e p)

theorem read_dispatchExtra (digit : ℕ) (N : Reads S n) (bound : Poly S.n n) :
    Reads S (fun i => dispatchExtra (n i) digit) :=
  ((Reads.const _ 12).mul (Rounds.read_h N bound)).add
    (((Reads.const _ 16).mul (N.add (.const _ 1))).div (.const _ digit))

theorem dispatchExtra_poly (digit : ℕ) (bound : Poly S.n n) :
    Poly S.n (fun i => dispatchExtra (n i) digit) := by
  have p := bound.add (.const _ 1)
  exact ((Poly.const _ 12).mul (p.le fun i => Rounds.h_le (n i))).add
    (((Poly.const _ 16).mul p).le fun _ => Nat.div_le_self ..)

namespace Fixed
variable {D : Design} {c digit : ℕ} (F : Fixed D c digit)

theorem read_dispatchSpace (N : Reads S n) (bound : Poly S.n n) :
    Reads S (fun i => F.dispatchSpace (n i)) :=
  (read_budget D.spaceRate (F.degree+dispatchDegree digit (2^F.base.phi) F.K) N bound).mul
    ((Reads.const _ 2).power (read_dispatchExtra digit N bound) (dispatchExtra_poly digit bound))

theorem read_dispatchTime (k : ℕ) (N : Reads S n) (bound : Poly S.n n) :
    Reads S (fun i => F.dispatchTime k (n i)) :=
  (read_budget D.timeRate (F.degree+F.base.height k+11) N bound).mul
    ((Reads.const _ 2).power ((N.div (.const _ k)).add (read_dispatchExtra digit N bound))
      ((bound.le fun _ => Nat.div_le_self ..).add (dispatchExtra_poly digit bound)))

theorem dispatch_width (k : ℕ) (N : Reads S n) (bound : Poly S.n n) :
    Poly S.n (fun i => (F.dispatchSpace (n i)).log2) ∧
    Poly S.n (fun i => (F.dispatchTime k (n i)).log2) :=
  ⟨(F.read_dispatchSpace N bound).log_poly,(F.read_dispatchTime k N bound).log_poly⟩

end Fixed
end
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.Fixed.dispatch_width
