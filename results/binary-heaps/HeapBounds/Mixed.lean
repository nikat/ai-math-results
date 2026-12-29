import HeapBounds.PairAdaptive
import HeapBounds.AdaptiveReduced
import HeapBounds.EdgeSubset
import HeapBounds.StakeDone

/-!
# Reduced price hypotheses for the construction

Both directions of the reduction are proved. The two ordinary and
adaptive calculations can integrate a sum of products instead of
expanding the full cross product of the children. The signed changes
use one test for each retained source, word and exact price.
-/
namespace HeapBounds
open Filter Topology Truncation Concrete Boundary TermCheck.Payload
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace Truncation.Concrete.Count.Reduced
open Execute

def normalize {x : ℝ} (p : Value (x * Adaptive.total)) : Value x := by
  let t := ratio 2316250250 5277102221 (by decide)
  refine ⟨mul p.part t,?_⟩
  rw [mul_val,p.valid,Adaptive.total_eq]
  norm_num [t,ratio_val]
  ring

theorem same {x : ℝ} (p q : Value x) (r : Slice) :
    agree p.part r = true ↔ agree q.part r = true :=
  ⟨fun h => Reduce.agree_of_price q r (of_decide_eq_true h).1 (match_value p r h),
   fun h => Reduce.agree_of_price p r (of_decide_eq_true h).1 (match_value q r h)⟩

def ordinary (e : Call) :=
  agree (Profile.quote (Concrete.letters e.word)).part e.first

def alternative (e : Call) :=
  let w := Concrete.letters e.word
  if e.word = [] then true else
    agree (normalize (Adaptive.Joint.initialAdaptive Adaptive.total_pos w)).part e.first &&
    agree (normalize (Adaptive.Joint.initialControl Adaptive.total_pos w)).part e.control

theorem ordinary_eq (e : Call) : ordinary e = Execute.plain e := by
  apply Bool.eq_iff_iff.mpr
  exact same (Profile.quote _) (Costed.price fundamental _) _

theorem alternative_eq (e : Call) : alternative e = Execute.change e := by
  unfold alternative Execute.change
  dsimp only
  split
  · rfl
  · apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,Bool.and_eq_true]
    exact and_congr (same (normalize (Adaptive.Joint.initialAdaptive Adaptive.total_pos _))
        (Costed.price (initial true) _) _)
      (same (normalize (Adaptive.Joint.initialControl Adaptive.total_pos _))
        (Costed.price (initial false) _) _)

def checks := Reduce.ordinaryRows.all ordinary &&
  Reduce.adaptiveRows.all alternative && Unique.rows.all Unique.test

theorem iff_checks : Execute.tested = true ↔ checks = true := by
  have edge : Unique.rows.all Unique.test = true ↔
      mergesCheck = true ∧ visitsCheck = true := by
    refine ⟨Unique.enough,fun h => ?_⟩
    have t := Unique.two.mpr h
    exact List.all_eq_true.mpr fun e he =>
      List.all_eq_true.mp t e (List.mem_filter.mp he).1
  rw [Adaptive.reduced,checks,funext ordinary_eq,funext alternative_eq]
  simp only [Reduce.remaining,Reduce.ordinary,Reduce.adaptive,Bool.and_eq_true,edge,and_assoc]

theorem prices (h : checks = true) : EndpointPrices :=
  prices_of_checks (iff_checks.mpr h)

end Truncation.Concrete.Count.Reduced

theorem from_mixed {L : ℕ → Ledger} (h : Count.Reduced.checks = true)
    (r : LowerRun L kernels) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 :=
  from_boundary Stake.classes (Count.Reduced.prices h) r

end
end HeapBounds

#print axioms HeapBounds.Truncation.Concrete.Count.Reduced.iff_checks
#print axioms HeapBounds.from_mixed
