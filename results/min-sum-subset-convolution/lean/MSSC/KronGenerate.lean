import MSSC.KronSearch
import MSSC.KronBudget
import MSSC.KronTrivial

/-! Specialize the arithmetic bound to the particular plan returned by
deterministic search, at every length. The setup is independent of
the length and all batch data. -/
namespace MSSC.Kron
variable {p q s B : Nat} {T : Tensor3 p q s} {a : Fin p} {b : Fin q} {c : Fin s}

theorem trivial_fits (T : Tensor3 p q s) (h : p*q ≤ B) : Fits T B :=
  ⟨1,Nat.zero_lt_one,trivialPlan T,trivialPlan_correct T,budget T h⟩

theorem generate_budget (h : Fits T B) (one : T a b c = 1)
    (hB : 0 < B) (hp : p ≤ B) (hq : q ≤ B) (hs : s ≤ B) :
    let d := generate T B h
    BatchBudget B d.pos T d.terms a b c :=
  batch_budget _ (generate_spec h).1 one hB hp hq hs (generate_spec h).2

theorem generate_profile (rank : Profile.RankInput T) (one : T a b c = 1)
    (hp : p ≤ 2^Profile.budgetBits) (hq : q ≤ 2^Profile.budgetBits) (hs : s ≤ 2^Profile.budgetBits) :
    let d := generate T (2^Profile.budgetBits) (profile_fits rank)
    BatchBudget (2^Profile.budgetBits) d.pos T d.terms a b c :=
  generate_budget (profile_fits rank) one (Nat.pow_pos (by decide)) hp hq hs

end MSSC.Kron
