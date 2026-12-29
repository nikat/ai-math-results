import HeapBounds.NavRule
import HeapBounds.PhysicalHistory
import HeapBounds.PairingObserve

/-! All passes are observed on the original ranks. The revealing
history includes each list of physical outputs. No uniformity
assumption on a sorted sublist is needed. -/
namespace HeapBounds.Upper.Wake
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Forest
open Inventory Inventory.Lower Inventory.Lower.Sorting Inventory.Pairing Policy
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option Elab.async false
set_option pp.maxSteps 3000

variable {s : Shelf} {k d : ℕ} {rs : List ℕ}

def room (rs : List ℕ) := pack (rs.map single)
def frame (rs : List ℕ) (l : List (Row s d)) :=
  pair (room rs) (pack (l.map Row.before))

structure Recorded (rs : List ℕ) (xs : Sample k → List (Row s d)) : Prop where
  roots : rs.length = 2^d-1
  size : ∀ σ, (xs σ).length = 2^d
  record : ∃ (A : Type) (x : Sample k → A) (f : A → Forest),
    History x f ∧ (∀ σ τ, x σ = x τ → xs σ = xs τ) ∧
    ∀ σ, Same (frame rs (xs σ)) (f (x σ))

namespace Rule

variable [Fintype s.live.a.S] [LinearOrder s.live.a.S] (r : Rule s)
    {xs : Sample k → List (Row s (d+1))}


def result (r : Rule s) (d k : ℕ) (rs : List ℕ) (l : List (Row s (d+1))) (σ : Sample k) :=
  (r.jobs d k rs l).map ((r.p.task d).outcome (value σ))

def forward (r : Rule s) (d k : ℕ) (rs : List ℕ) (l : List (Row s (d+1))) (σ : Sample k) :=
  (r.result d k rs l σ).map (r.p.output d)

theorem before_pass {l : List (Row s (d+1))}
    (hr : rs.length = 2^(d+1)-1) (hl : l.length = 2^(d+1)) :
    Even l.length ∧ (rs.take (2^d)).length = (r.pairs d k l).length ∧
    (r.jobs d k rs l).length = 2^d ∧
    Same ((Ctx.snd Ctx.hole (room (rs.drop (2^d)))).plug
      ((r.p.task d).prior (r.jobs d k rs l))) (frame rs l) := by
  have he : Even l.length := by rw [hl,pow_succ,mul_comm]; exact even_two_mul _
  have hy : (r.pairs d k l).length = 2^d := by
    have e := r.P.total_length k (Row.label r.o.normal r.fallback) r.test l he
    rw [hl,pow_succ,mul_comm] at e
    unfold pairs
    omega
  have ht : (rs.take (2^d)).length = (r.pairs d k l).length := by
    rw [List.length_take,hy,hr,pow_succ]
    omega
  refine ⟨he,ht,by rw [jobs,List.length_zip,ht,min_self,hy],?_⟩
  have q := r.p.prior_perm d (rs.take (2^d)) (r.pairs d k l) l ht
    (r.P.total_permutation k _ r.test l he)
  refine ((Same.refl (room (rs.drop (2^d)))).pairs q).trans ?_
  refine (Forest.assoc _ _ _).symm.trans (Same.pairs ?_ (Same.refl _))
  refine (Forest.comm _ _).trans ((pack_append _ _).symm.trans ?_)
  rw [← List.map_append,List.take_append_drop]
  exact Same.refl _

end Rule
end
end HeapBounds.Upper.Wake

#print axioms HeapBounds.Upper.Wake.Rule.before_pass
