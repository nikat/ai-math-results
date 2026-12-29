import HeapBounds.Main

namespace HeapBounds
open Filter Topology Pricing

/-- Outward bounds in units of 10^(-19). The extra unit at the right end
is essential because the central estimate has been rounded down. -/
def Row (r A em ep : ℝ) : Prop :=
  A - em ≤ 10^19 * r ∧ 10^19 * r ≤ A + 1 + ep

structure Rows (b a g f : ℝ) : Prop where
  ordinary : Row b 15190252181447340969 1580958 288082749
  firstFive : Row a (-77245532640542) 2582336 2582336
  formation : Row g (-278747881121914) 8905734 8905734
  firstAbove : Row f (-133128891154529) 3206903 3206903

theorem Rows.enclose {b a g f : ℝ} (h : Rows b a g f) :
    b + a + g + f ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523 := by
  obtain ⟨⟨b₁,b₂⟩,⟨a₁,a₂⟩,⟨g₁,g₂⟩,⟨f₁,f₂⟩⟩ := h
  apply enclosure <;> constructor <;> linarith

/-- Exact finite dyadic telescoping identity underlying the ordinary tail. -/
theorem tail_step (k : ℕ) (B : ℝ) :
    (2 * ((k:ℝ) + 2) + B) / 2^(k+1) =
      (2 * ((k:ℝ) + 1) + B) / 2^(k+2) +
      (2 * ((k:ℝ) + 3) + B) / 2^(k+2) := by
  rw [show k + 2 = k + 1 + 1 from rfl, pow_succ _ (k+1)]
  field_simp
  ring

/-- The endpoint calculation plus local laws gives a comparison bound on
the full sequence and a two-sided enclosure on the perfect-input limit. -/
theorem certified_application {L p b a} (h : LocalLaws L p b a)
    (rows : Rows b a (guards p) (firsts p)) :
    ∃ r ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      Tendsto (fun k => (L k).f8) atTop (𝓝 r) ∧
      limsup (fun n : ℕ => optCost n / (n : ℝ)) atTop ≤ r ∧
      Achievable 1.518977 := by
  refine ⟨_,rows.enclose,h.limit,?_,?_⟩
  · rw [optCost_limsup,variational]
    apply le_of_forall_gt_imp_ge_of_dense
    intro c hc
    exact csInf_le perfectRate_bddBelow (rate_of_limit h.programs h.limit hc)
  · exact (rate_of_limit h.programs h.limit (rows.enclose.2.trans_lt (by norm_num))).achievable

end HeapBounds
