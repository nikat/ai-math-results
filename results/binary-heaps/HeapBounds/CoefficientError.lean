import HeapBounds.NumericalLimit

/-! An exact expression for the constant and an explicit error bound
at any height starting with 50. This bound concerns the full routed
sums, before deleting low-mass paths and rounding the retained terms. -/
namespace HeapBounds.Truncation.Concrete
open Filter Topology Pricing Boundary Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option Elab.async false

def coefficient := limUnder atTop kernels.series.sum

theorem coefficient_limit : Tendsto kernels.series.sum atTop (𝓝 coefficient) ∧
    coefficient ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523 := by
  obtain ⟨r,hr,t⟩ := numerical_limit
  unfold coefficient
  rw [t.limUnder_eq]
  exact ⟨t,hr⟩

namespace Tail

def Budget (a b : ℕ → ℝ) :=
  ∀ n ≥ 50, |a (n+1)-a n| ≤ b n-b (n+1)

theorem Budget.add {a b c d : ℕ → ℝ} (p : Budget a b) (q : Budget c d) :
    Budget (fun n => a n + c n) (fun n => b n + d n) := by
  intro n hn
  dsimp
  rw [add_sub_add_comm,add_sub_add_comm (b n)]
  exact (abs_add_le _ _).trans (add_le_add (p _ hn) (q _ hn))

def bound (k s : ℕ) (r : ℝ) (n : ℕ) := hitCharge k s r / 2^n

theorem estimate {k s : ℕ} {r d c : ℝ} (e : RawChange k s r d c) :
    Budget e.seq (bound k s r) := geometric_step e.step

def extra : ℝ := hitCharge 5 1 scale5 +
  (hitCharge 6 0 (y/128) + hitCharge 7 0 (q7/256) + hitCharge 8 0 (q8/512)) +
  (hitCharge 6 1 (scale6*accept6) + hitCharge 7 1 scale7 + hitCharge 8 1 scale8)

theorem extra_le : extra ≤ 40 := by
  norm_num [extra,hitCharge,finishBound,visitBound,scale5,scale6,scale7,scale8,
    accept6_exact,q7,q8,w7,w6,v,t,x,y,z]

theorem full (r : Raw) : Budget r.seq.sum (fun n => ((n:ℝ)+168)/2^n) := by
  have h : Budget r.ordinary.seq ordinaryTail := ordinary_step r.ordinary.step
  have g := ((estimate r.g6).add (estimate r.g7)).add (estimate r.g8)
  have j := ((estimate r.j6).add (estimate r.j7)).add (estimate r.j8)
  have all := ((h.add (estimate r.firstFive)).add g).add j
  intro n hn
  refine (all n hn).trans ?_
  unfold bound ordinaryTail
  push_cast
  rw [show n+1+1 = n+2 by omega]
  simp only [pow_succ]
  have key := div_le_div_of_nonneg_right extra_le (show 0 ≤ 2*(2:ℝ)^n by positivity)
  unfold extra at key
  simp only [div_eq_mul_inv,mul_inv_rev] at key ⊢
  linarith only [key]
end Tail

theorem coefficient_error (n : ℕ) (hn : 50 ≤ n) :
    |coefficient - kernels.series.sum n| ≤ ((n:ℝ)+168)/2^n := by
  obtain ⟨r,e⟩ := raw_sequence
  have h := Tail.full r
  rw [e] at h
  exact limit_drift (T:=fun i => ((i:ℝ)+168)/2^i) coefficient_limit.1
    (fun _ _ => by positivity) (fun m hm => h m (hn.trans hm))

def increment (n : ℕ) := kernels.series.sum (n+1) - kernels.series.sum n

theorem absolute : Summable (fun n => |increment n|) := by
  obtain ⟨r,e⟩ := raw_sequence
  have h := Tail.full r
  rw [e] at h
  let b (n : ℕ) := (((n+50:ℕ):ℝ)+168)/2^(n+50)
  apply (summable_nat_add_iff 50).mp
  refine summable_of_sum_range_le (c:=b 0) (fun _ => abs_nonneg _) fun N => ?_
  calc
    _ ≤ ∑ i ∈ range N, (b i - b (i+1)) := by
      apply sum_le_sum
      intro i _
      unfold b
      rw [show i+1+50 = i+50+1 by omega]
      exact h (i+50) (by omega)
    _ = b 0 - b N := by
      rw [← neg_sub (b N),← sum_range_sub b,← sum_neg_distrib]
      simp only [neg_sub]
    _ ≤ b 0 := sub_le_self _ (by unfold b; positivity)

theorem series_value : coefficient = kernels.series.sum 0 + ∑' n, increment n := by
  have t := absolute.of_abs.hasSum.tendsto_sum_nat
  simp only [increment,sum_range_sub] at t
  have u := tendsto_nhds_unique (coefficient_limit.1.sub_const (kernels.series.sum 0)) t
  exact (sub_eq_iff_eq_add'.mp u)

theorem ledger_limit {L : ℕ → Ledger} (r : LowerRun L kernels) :
    Tendsto (fun k => (L k).f8) atTop (𝓝 coefficient) := by
  obtain ⟨w,eq⟩ := raw_sequence
  obtain ⟨b,a,p,e,h⟩ := w.complete
  have d := r.decomposition
  rw [← eq,← h] at d
  have t := coefficient_limit.1
  rw [← eq,← h] at t
  rw [tendsto_nhds_unique t e.sum_limit]
  exact (Decomposition.laws (e:=e) d).limit

end
end HeapBounds.Truncation.Concrete

#print axioms HeapBounds.Truncation.Concrete.coefficient_error
#print axioms HeapBounds.Truncation.Concrete.absolute
#print axioms HeapBounds.Truncation.Concrete.series_value
#print axioms HeapBounds.Truncation.Concrete.ledger_limit
