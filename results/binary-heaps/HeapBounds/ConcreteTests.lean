import HeapBounds.CloseTwin
import HeapBounds.StakeDone

/-!
# Finite numerics before the asymptotic argument

The class probabilities and empty price are supplied internally. Each
remaining test compares integers computed from fixed lotteries.
-/
namespace HeapBounds
open Filter Topology Truncation Concrete Concrete.Boundary
open Concrete.Count Concrete.Count.Execute TermCheck.Payload
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def remainingPrices := (baseData5.tail.all plain) && adaptiveCheck && mergesCheck && visitsCheck

theorem plain_ok (e : Call) (hp : 0 < e.first.den)
    (h : plainCost law63 (Concrete.letters e.word) = e.first.real) :
    plain e = true := by
  suffices ∀ p : Part, p.val = e.first.real → agree p e.first = true from
    this _ ((Costed.price fundamental (Concrete.letters e.word)).valid.trans h)
  intro p eq
  rw [Part.val,Slice.real,div_eq_div_iff (by exact_mod_cast p.pos.ne')
    (by exact_mod_cast hp.ne')] at eq
  exact decide_eq_true (show 0 < e.first.den ∧
    (p.num:ℤ)*e.first.den = e.first.num*p.den from ⟨hp,by exact_mod_cast eq⟩)

theorem ordinary_first :
    plain ⟨[],1508753032991807861339943266084254,⟨6066896,3075975⟩,⟨0,1⟩⟩ = true := by
  apply plain_ok _ (by decide)
  refine Closing.ordinary_empty.trans ?_
  norm_num [Slice.real]

theorem endpoint_checks (h : remainingPrices = true) : EndpointPrices := by
  apply prices_of_checks
  have b : ordinaryCheck = (plain
      ⟨[],1508753032991807861339943266084254,⟨6066896,3075975⟩,⟨0,1⟩⟩ &&
      baseData5.tail.all plain) := rfl
  rw [Execute.tested,b,ordinary_first,Bool.true_and]
  exact h

theorem from_evaluations {L : ℕ → Ledger}
    (h : remainingPrices = true) (r : LowerRun L kernels) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 :=
  from_boundary Stake.classes (endpoint_checks h) r

end
end HeapBounds

#print axioms HeapBounds.ordinary_first
#print axioms HeapBounds.from_evaluations
