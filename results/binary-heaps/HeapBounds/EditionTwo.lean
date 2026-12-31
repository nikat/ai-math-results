import HeapBounds.ShortGrid
import HeapBounds.PackBound
import HeapBounds.Main

/-! The adaptive coefficient and the all-size optimum in a common statement. -/
namespace HeapBounds
open Filter Topology Truncation Concrete

/-- Convergence, both variational formulas and finite tests for every strict
threshold. A test uses an actual program with its cost averaged over all ranks. -/
theorem finite_certificates :
    Antitone adjustedOpt ∧
    Tendsto (fun n : ℕ => optCost n / (n:ℝ)) atTop (𝓝 (sInf {c : ℝ | Achievable c})) ∧
    sInf (Set.range adjustedOpt) = sInf {c : ℝ | Achievable c} ∧
    (∀ n : ℕ, sInf {c : ℝ | Achievable c} * (n+1) ≤
      optCost n + pathBound (n+1).log2) ∧
    ∀ b : ℝ,
      (sInf {c : ℝ | Achievable c} < b ↔
        ∃ (k : ℕ) (s : Tree) (p : Prog), Perfect k s ∧ Fits s.keys.length s ∧
          Good s.keys.length s p ∧ mean s.keys.length p + 2*((k:ℝ)+1) < b * (2:ℝ)^k) ∧
      (sInf {c : ℝ | Achievable c} < b ↔ ∃ n, PathTest b n) ∧
      (sInf {c : ℝ | Achievable c} < b → ∀ᶠ n in atTop, PathTest b n) := by
  refine ⟨adjustedOpt_antitone, optCost_per_key_limit, adjustedOpt_inf,
    fun n => optCost_path_lower Nat.lt_log2_self, fun b => ⟨?_, pathTest_iff b,
      pathTest_eventually⟩⟩
  rw [← optCost_limsup]
  exact finite_criterion b

/-- The narrow interval describes the explicit algorithm. Its upper endpoint
also bounds the limiting optimum, whose value need not equal the coefficient. -/
theorem adaptive_sharp :
    coefficient ∈ Set.Icc (1.5189763059147676622 : ℝ) 1.5189763059149868007 ∧
    (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
      Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 coefficient)) ∧
    Tendsto (fun n : ℕ => optCost n / (n:ℝ)) atTop (𝓝 (sInf {c : ℝ | Achievable c})) ∧
    sInf {c : ℝ | Achievable c} ≤ coefficient ∧
    coefficient < 1.518976305915 ∧ Achievable 1.518976305915 := by
  have hb := adaptive_coefficient.2.2.1
  rw [optCost_per_key_limit.limsup_eq] at hb
  exact ⟨⟨by linarith only [ShortGrid.enclosure.1], by linarith only [ShortGrid.enclosure.2]⟩,
    adaptive_coefficient.2.1, optCost_per_key_limit, hb,
    by linarith only [ShortGrid.enclosure.2], ShortGrid.improved⟩

end HeapBounds
