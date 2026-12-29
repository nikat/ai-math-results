import HeapBounds.SourceFilter

/-! The score tests factor through the truncated score. Once the two
scores are fixed, the two summands use the two possible orientations. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

private theorem clipped (s : Source) (x y : S31) (hy : right31 y = false) :
    filter s (thirtyOne.unknown x y) =
    (!right31 x && keep s (min 10 (score31 x)) (min 10 (score31 y))) := by
  have a : (score31 x + score31 y ≤ 8) ↔
      (min 10 (score31 x) + min 10 (score31 y) ≤ 8) := by omega
  have b : (score31 x + score31 y = 9) ↔
      (min 10 (score31 x) + min 10 (score31 y) = 9) := by omega
  have c : (9 < score31 x + score31 y) ↔
      (9 < min 10 (score31 x) + min 10 (score31 y)) := by omega
  cases s <;> simp [filter,scoreX,scoreV,scoreZ,score63,unreserved,Level.unknown,keep,hy,a,b,c]

def terms (s : Source) (f g : S31 → ℝ) (z : S31 ⊕ P31) (y : S31) :=
  ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, (if keep s i j then (1:ℝ) else 0) *
    (receive i f z * slot j g y + receive i g z * slot j f y)

theorem return_eq (s : Source) (f g : S31 → ℝ) (z : S31 ⊕ P31) (y : S31)
    (hy : right31 y = false) :
    valueU (filter s) f g (thirtyOne.returned y z) = 1/2 * terms s f g z y := by
  unfold terms
  cases z with
  | inr w => simp [valueU,Level.returned,average,receive]
  | inl x =>
    have h (t : S31) : min 10 (score31 t) ∈ Finset.range 11 :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
    rw [Finset.sum_eq_single_of_mem _ (h x)]
    · rw [Finset.sum_eq_single_of_mem _ (h y)]
      · change Dist.indicator (filter s) (thirtyOne.unknown x y) *
          Prob.half.combine (f x * g y) (f y * g x) = _
        unfold Dist.indicator
        rw [clipped s x y hy]
        cases h₁ : right31 x <;> cases h₂ : keep s (min 10 (score31 x)) (min 10 (score31 y)) <;>
          simp [receive,slot,h₁,Prob.half,Prob.reciprocal,Prob.combine]
        ring
      · intro j _ hj
        simp [slot,Ne.symm hj]
    · intro i _ hi
      simp [receive,slot,Ne.symm hi]

private theorem eval_sum {α : Type} (d : Dist α) (n : ℕ) (f : α → ℕ → ℝ) :
    d.eval (fun x => ∑ i ∈ Finset.range n, f x i) =
      ∑ i ∈ Finset.range n, d.eval (fun x => f x i) := by
  induction n with
  | zero => simp [Dist.const]
  | succ n ih => simp only [Finset.sum_range_succ,Dist.add,ih]

theorem sum_terms (s : Source) (h : isDirected s = false) (d e : Dist S31)
    (f g : S31 → ℝ) :
    d.eval (fun x => e.eval fun y =>
      (thirtyOne.low true x).out.eval fun z => terms s (focus s f) g z y) =
    component s d e f g := by
  rw [component,h,ite_eq_right (by decide)]
  simp only [terms,eval_sum,Dist.mul,Dist.add,Dist.scale_right,lowBin,bin]
  simp only [ite_mul,one_mul,zero_mul]

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge
