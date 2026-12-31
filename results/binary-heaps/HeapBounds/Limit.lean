import HeapBounds.AllSizes

/-! Consequences of convergence for the dyadic subsequence and the
limsup formulation of the finite criterion. -/

namespace HeapBounds
open Filter Topology

theorem perfect_per_key_limit :
    Tendsto (fun k : ℕ => optCost (2^k-1) / ((2^k-1 : ℕ) : ℝ))
      atTop (𝓝 (sInf {c : ℝ | Achievable c})) := by
  have grow : Tendsto (fun k : ℕ => 2^k-1 : ℕ → ℕ) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k => by
      have h : k < 2^k := Nat.lt_two_pow_self
      change k ≤ _
      omega) tendsto_id
  exact optCost_per_key_limit.comp grow

theorem optCost_limsup :
    limsup (fun n : ℕ => optCost n / (n : ℝ)) atTop = sInf {c : ℝ | Achievable c} := by
  exact optCost_per_key_limit.limsup_eq

end HeapBounds

#print axioms HeapBounds.optCost_min
#print axioms HeapBounds.adjustedOpt_antitone
#print axioms HeapBounds.adjustedOpt_limit
#print axioms HeapBounds.perfect_optCost_limit
#print axioms HeapBounds.optCost_eventually_eps
#print axioms HeapBounds.perfect_per_key_limit
#print axioms HeapBounds.optCost_limsup
