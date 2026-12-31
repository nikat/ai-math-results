import HeapBounds.Limit
import HeapBounds.Accounting

namespace HeapBounds
open Filter Topology

/-- The asymptotic comparison problem has a finite strict-threshold test.
The witness in the right hand side has a genuine input program, and its
mean counts comparisons on all permutations. -/
theorem finite_criterion (b : ℝ) :
    limsup (fun n : ℕ => optCost n / (n : ℝ)) atTop < b ↔
    ∃ (k : ℕ) (s : Tree) (p : Prog), Perfect k s ∧ Fits s.keys.length s ∧
      Good s.keys.length s p ∧
      mean s.keys.length p + 2*((k:ℝ)+1) < b * (2:ℝ)^k := by
  rw [optCost_limsup,variational]
  constructor
  · intro h
    obtain ⟨d,hd,hdb⟩ := exists_lt_of_csInf_lt ⟨4,perfectRate_four⟩ h
    obtain ⟨k,s,p,hs,fs,gp,hp⟩ := (show PerfectRate d from hd)
    exact ⟨k,s,p,hs,fs,gp,hp.trans_lt (mul_lt_mul_of_pos_right hdb (by positivity))⟩
  · rintro ⟨k,s,p,hs,fs,gp,hp⟩
    let d := (mean s.keys.length p + 2*((k:ℝ)+1)) / (2:ℝ)^k
    have hd : PerfectRate d := by
      refine ⟨k,s,p,hs,fs,gp,?_⟩
      unfold d
      rw [div_mul_cancel₀ _ (by positivity)]
    exact (csInf_le perfectRate_bddBelow hd).trans_lt ((div_lt_iff₀ (by positivity)).mpr hp)

/-- The perfect-size limit and the all-size limsup are exactly the infimum
of the finite achievable rates. No numerical or local hypotheses. -/
theorem binary_heaps :
    Antitone adjustedOpt ∧
    Tendsto adjustedOpt atTop (𝓝 (sInf {c : ℝ | PerfectRate c})) ∧
    Tendsto (fun k : ℕ => optCost (2^k-1) / ((2^k-1 : ℕ) : ℝ)) atTop
      (𝓝 (sInf {c : ℝ | PerfectRate c})) ∧
    limsup (fun n : ℕ => optCost n / (n : ℝ)) atTop = sInf {c : ℝ | PerfectRate c} ∧
    sInf {c : ℝ | Achievable c} = sInf {c : ℝ | PerfectRate c} := by
  rw [← variational]
  exact ⟨adjustedOpt_antitone, adjustedOpt_limit, perfect_per_key_limit, optCost_limsup, rfl⟩

/-- Application to the adaptive construction. The independent local laws
and the price estimates are explicit hypotheses of this declaration. -/
theorem adaptive_limsup {L p b a} (h : LocalLaws L p b a)
    (hb : b ≤ 1.519025219) (ha : a ≤ -0.0000077245) (hp : Pricing.UpperPrices p) :
    limsup (fun n : ℕ => optCost n / (n : ℝ)) atTop < 1.51898 := by
  rw [optCost_limsup]
  exact (csInf_le achievable_bddBelow (from_accounting h hb ha hp)).trans_lt (by norm_num)

end HeapBounds
