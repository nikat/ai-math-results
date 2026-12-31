import HeapBounds.Limit

/-! # Passing an exact limiting cost from perfect trees to all input sizes

Follow the incomplete child of each node. At each level exactly one sibling
is perfect. The comparison cost of its program transfers without loss under
relabeling. We bound the absolute deviation of the total cost by a single
finite sum along this path, independent of the requested accuracy. -/

namespace HeapBounds
open HeapBounds.Tree Filter Topology Finset

/-- Both subprograms are executed in full, whatever the cost of the sift. -/
theorem mean_join_lower (n x : ℕ) (p q : Prog) :
    mean n p + mean n q ≤ mean n (join x p q) := by
  unfold mean
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro σ _
  simp only [join, Prog.cost_bind, Nat.cast_add]
  exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))

namespace Spine

/-- Cost coefficient realized by one perfect program at height k. -/
private def Realized (k : ℕ) (a : ℝ) : Prop :=
  ∃ (s : Tree) (p : Prog), Perfect k s ∧ Fits s.keys.length s ∧
    Good s.keys.length s p ∧ mean s.keys.length p = a * (2 : ℝ)^k

/-- The finitely many unspecified heights may use optimal programs. -/
private theorem extend {c : ℕ → ℝ} {r : ℝ} (h : Tendsto c atTop (𝓝 r))
    (hc : ∀ᶠ k in atTop, Realized k (c k)) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 r) ∧ ∀ k, Realized k (d k) := by
  classical
  let d := fun k => if Realized k (c k) then c k else
    optCost (2^k - 1) / (2 : ℝ)^k
  refine ⟨d, h.congr' (hc.mono fun k hk => (ite_eq_left hk).symm), ?_⟩
  intro k
  by_cases hk : Realized k (c k)
  · simpa only [d, ite_eq_left hk] using hk
  · obtain ⟨t,p,ht,ft,g,e⟩ := adjustedOpt_witness k
    refine ⟨t,p,ht,ft,g,?_⟩
    rw [adjustedOpt, div_mul_cancel₀ _ (by positivity)] at e
    simp only [d, ite_eq_right hk, div_mul_cancel₀ _ (show (2 : ℝ)^k ≠ 0 by positivity)]
    exact add_right_cancel e

/-- The two possible sibling heights are i and i + 1. -/
private def sibling (c : ℕ → ℝ) (r : ℝ) (i : ℕ) : ℝ :=
  (|c i - r| + 2 * |c (i+1) - r|) * (2 : ℝ)^i

/-- Include the cost of merging the two children. -/
private def charge (c : ℕ → ℝ) (r : ℝ) (i : ℕ) : ℝ :=
  sibling c r i + 2 * ((i : ℝ) + 1)

/-- A uniform error bound for all incomplete paths of length h. -/
private def total (c : ℕ → ℝ) (r : ℝ) (h : ℕ) : ℝ :=
  2 * |r| + ∑ i ∈ range h, charge c r i

private theorem sibling_program {c : ℕ → ℝ} (r : ℝ) (hc : ∀ k, Realized k (c k))
    {n i j : ℕ} {t : Tree} (hj : j = i ∨ j = i + 1) (ht : Perfect j t) (ft : Fits n t) :
    ∃ p, Good n t p ∧
      |mean n p - r * ((t.keys.length : ℝ) + 1)| ≤ sibling c r i := by
  obtain ⟨s,p,hs,fs,g,e⟩ := hc j
  obtain ⟨q,gq,eq⟩ := embed_perfect_eq hs ht fs ft g
  refine ⟨q,gq,?_⟩
  have cnt : (t.keys.length : ℝ) + 1 = (2 : ℝ)^j := by exact_mod_cast ht.count
  rw [eq,e,cnt,← sub_mul,abs_mul,abs_of_pos (show 0 < (2 : ℝ)^j by positivity)]
  unfold sibling
  rcases hj with rfl | rfl
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · rw [pow_succ]
    calc
      _ = 2 * |c (i+1) - r| * (2 : ℝ)^i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- During a join, deviations add up to the extra comparisons of the sift. -/
private theorem step {c : ℕ → ℝ} {r : ℝ} {i n x : ℕ} {l t : Tree} {p q : Prog}
    {A B : ℝ} (hs : Complete (i+1) (node x l t)) (gp : Good n l p) (gq : Good n t q)
    (ap : |mean n p - r * ((l.keys.length : ℝ) + 1)| ≤ A)
    (aq : |mean n q - r * ((t.keys.length : ℝ) + 1)| ≤ B)
    (ab : A + B = total c r i + sibling c r i) :
    ∃ w, Good n (node x l t) w ∧
      |mean n w - r * (((node x l t).keys.length : ℝ) + 1)| ≤ total c r (i+1) := by
  obtain ⟨g,u⟩ := join_spec x gp gq
  have lo := mean_join_lower n x p q
  have ht : ((max l.ht t.ht : ℕ) : ℝ) ≤ (i : ℝ) + 1 := by
    exact_mod_cast Nat.le_of_succ_le_succ hs.size.1
  have eq : total c r (i+1) = A + B + 2 * ((i : ℝ) + 1) := by
    rw [ab]
    simp only [total, sum_range_succ, charge, add_assoc]
  refine ⟨_,g,?_⟩
  rw [eq]
  simp only [keys,List.length_cons,List.length_append,Nat.cast_add,Nat.cast_one]
  obtain ⟨p₁,p₂⟩ := abs_le.mp ap
  obtain ⟨q₁,q₂⟩ := abs_le.mp aq
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i], by linarith⟩

/-- Each constructed program comes with a deterministic error estimate.
Its choice is independent of any epsilon used later to prove convergence. -/
private theorem build {c : ℕ → ℝ} (r : ℝ) (hc : ∀ k, Realized k (c k))
    {n h : ℕ} {t : Tree} (ht : Complete h t) (ft : Fits n t) :
    ∃ p, Good n t p ∧
      |mean n p - r * ((t.keys.length : ℝ) + 1)| ≤ total c r h := by
  induction ht with
  | zero =>
    refine ⟨.pure nil,fun _ => ⟨rfl,.refl _,trivial,trivial⟩,?_⟩
    simp [mean, Prog.cost, keys, total]
    linarith [abs_nonneg r]
  | @tip x =>
    refine ⟨.pure (node x nil nil),fun _ => ⟨rfl,.refl _,by simp [Prog.run,Heap,keys],trivial⟩,?_⟩
    norm_num [mean, Prog.cost, keys, total, abs_mul, mul_comm]
  | @left i x l t hl ht ih =>
    obtain ⟨p,gp,ap⟩ := ih ft.children.1
    obtain ⟨q,gq,aq⟩ := sibling_program r hc (.inl rfl) ht ft.children.2
    exact step (.left hl ht) gp gq ap aq rfl
  | @right i x l t hl ht ih =>
    obtain ⟨p,gp,ap⟩ := sibling_program r hc (.inr rfl) hl ft.children.1
    obtain ⟨q,gq,aq⟩ := ih ft.children.2
    exact step (.right hl ht) gp gq ap aq (add_comm _ _)

/-- Each level has sublinear cost deviation on its own dyadic scale. -/
private theorem small_charge {c : ℕ → ℝ} {r : ℝ} (h : Tendsto c atTop (𝓝 r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ i ≥ K, charge c r i ≤ ε * (2 : ℝ)^i := by
  have merge_limit :
      Tendsto (fun i : ℕ => 2 * ((i : ℝ) + 1) / (2 : ℝ)^i) atTop (𝓝 0) := by
    simpa only [adjustedOpt, add_div, add_sub_cancel_left, sub_self]
      using adjustedOpt_limit.sub perfect_optCost_limit
  have h' : Tendsto (fun i => c (i+1)) atTop (𝓝 r) :=
    h.comp (tendsto_add_atTop_nat 1)
  have cost_limit :
      Tendsto (fun i => |c i - r| + 2 * |c (i+1) - r| +
        2 * ((i : ℝ) + 1) / (2 : ℝ)^i) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using
      ((h.sub_const r).abs.add ((h'.sub_const r).abs.const_mul 2)).add merge_limit
  obtain ⟨K,hK⟩ := eventually_atTop.mp (cost_limit.eventually_lt_const hε)
  refine ⟨K,fun i hi => ?_⟩
  have v := mul_le_mul_of_nonneg_right (hK i hi).le (show 0 ≤ (2 : ℝ)^i by positivity)
  rw [add_mul,div_mul_cancel₀ _ (by positivity)] at v
  exact v

/-- Bound the finite prefix by a constant and the rest by a geometric sum.
This estimate holds even for trees shorter than the chosen cutoff. -/
private theorem total_bound {c : ℕ → ℝ} {r : ℝ} (h : Tendsto c atTop (𝓝 r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ j : ℕ, total c r j ≤ D + ε * (2 : ℝ)^j := by
  obtain ⟨K,hK⟩ := small_charge h hε
  refine ⟨total c r K,?_⟩
  intro j
  induction j with
  | zero =>
    have hs : 0 ≤ ∑ i ∈ range K, charge c r i := by
      apply sum_nonneg
      intro i _
      unfold charge sibling
      positivity
    simp only [total, range_zero, sum_empty, pow_zero]
    linarith
  | succ j ih =>
    by_cases hj : j < K
    · have b : ∑ i ∈ range (j+1), charge c r i ≤ ∑ i ∈ range K, charge c r i := by
        apply sum_le_sum_of_subset_of_nonneg (range_mono hj)
        intro i _ _
        unfold charge sibling
        positivity
      exact le_add_of_le_of_nonneg (add_le_add le_rfl b) (by positivity)
    · have e : total c r (j+1) = total c r j + charge c r j := by
        simp only [total, sum_range_succ, add_assoc]
      rw [e, pow_succ]
      linarith [hK j (le_of_not_gt hj)]

/-- Select a single family of admissible programs and retain its error
bound at the dyadic scale associated with each tree. -/
private theorem family {c : ℕ → ℝ} (r : ℝ) (hc : ∀ k, Realized k (c k)) :
    ∃ p : ℕ → Prog, ∀ n : ℕ, AdmissibleAt n (p n) ∧ ∃ j : ℕ,
      (2 : ℝ)^j ≤ (n : ℝ) + 1 ∧
      |mean n (p n) - r * ((n : ℝ) + 1)| ≤ total c r j := by
  have hx : ∀ n : ℕ, ∃ p, AdmissibleAt n p ∧ ∃ j : ℕ,
      (2 : ℝ)^j ≤ (n : ℝ) + 1 ∧
      |mean n p - r * ((n : ℝ) + 1)| ≤ total c r j := by
    intro n
    obtain ⟨j,t,ht,ft,len⟩ := complete_exists n
    obtain ⟨p,g,b⟩ := build r hc ht ft
    refine ⟨p,⟨j,t,ht,ft,len,g⟩,j,?_⟩
    have sz := ht.size.2.1
    rw [len] at sz b
    exact ⟨by exact_mod_cast sz, b⟩
  exact Classical.axiomOfChoice hx

end Spine

/-- Realizability of a limiting coefficient on all sufficiently tall perfect
trees implies realizability of the same exact limit on all input sizes. -/
theorem all_sizes {c : ℕ → ℝ} {r : ℝ} (h : Tendsto c atTop (𝓝 r))
    (hc : ∀ᶠ k in atTop, ∃ (s : Tree) (p : Prog), Perfect k s ∧ Fits s.keys.length s ∧
      Good s.keys.length s p ∧ mean s.keys.length p = c k * (2 : ℝ)^k) :
    ∃ p : ℕ → Prog, (∀ n, AdmissibleAt n (p n)) ∧
      Tendsto (fun n : ℕ => mean n (p n) / (n : ℝ)) atTop (𝓝 r) := by
  obtain ⟨d,hd,dd⟩ := Spine.extend h hc
  obtain ⟨p,hp⟩ := Spine.family r dd
  refine ⟨p,fun n => (hp n).1,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨D,hD⟩ := Spine.total_bound hd (half_pos hε)
  have big : ∀ᶠ n : ℕ in atTop, (D + ε/2 + |r|) / (ε/2) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [big, eventually_gt_atTop 0] with n hn hn'
  obtain ⟨j,js,b⟩ := (hp n).2
  have a := b.trans ((hD j).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left js (half_pos hε).le)))
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn'
  have room := (div_lt_iff₀ (half_pos hε)).mp hn
  rw [Real.dist_eq,div_sub' hn₀.ne',abs_div,abs_of_pos hn₀]
  apply (div_lt_iff₀ hn₀).mpr
  obtain ⟨a₁,a₂⟩ := abs_le.mp a
  exact abs_lt.mpr ⟨by linarith [neg_le_abs r],by linarith [le_abs_self r]⟩

end HeapBounds

#print axioms HeapBounds.all_sizes
