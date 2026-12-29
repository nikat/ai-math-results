import HeapBounds.RoutedTest

/-! Finite elimination on observables. A table of signed coefficients
has the reference forecast at each coordinate and reproduces every
observable that already has its reference forecast. No assumption is
made on the joint histogram outside these observables. -/
namespace HeapBounds.Inventory.Routed
open Truncation Truncation.Routing Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option Elab.async false


open Lower.Sorting (point)
variable {α : Type} [Fintype α] [DecidableEq α]

def correct (B : α → Count) (x : α) (q : Count) : α → Count :=
  fun i k s => B i k s + point x i * q k s

theorem correction (B : α → Count) (x : α) (q : Count) (f : α → ℝ) (k : ℕ) (s : Sample k) :
    cost (correct B x q) f k s = cost B f k s + f x * q k s := by
  simp [correct,cost,mul_add,sum_add_distrib,point]

theorem projection (A : α → Count) (d : Concrete.Dist α) (r : ℝ) :
    ∃ B, Follows B d r ∧ ∀ f, Good A d r f → cost B f = cost A f := by
  let works (t : Finset α) (f : α → ℝ) := Good A d r f ∧ ∀ i ∉ t, f i = 0
  suffices ∀ t, ∃ B, Follows B d r ∧ ∀ f, works t f → cost B f = cost A f by
    obtain ⟨B,hB,eq⟩ := this univ
    exact ⟨B,hB,fun f hf => eq f ⟨hf,by simp⟩⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun i _ _ => r * d.eval (point i),fun i => Forecast.const _,?_⟩
    intro f hf
    have z (i) := hf.2 i (notMem_empty _)
    funext k s
    simp [cost,z]
  | @insert x t _hx ih =>
    obtain ⟨B,hB,eq⟩ := ih
    by_cases h : ∃ f, works (insert x t) f ∧ f x ≠ 0
    · obtain ⟨f,hf,nz⟩ := h
      let q : Count := fun k s => (f x)⁻¹ * (cost A f k s - cost B f k s)
      have hq : Forecast q 0 := by
        have u : Forecast (cost A f) (r*d.eval f) := hf.1
        have v : Forecast (cost B f) (r*d.eval f) := hB.good f
        simpa only [sub_self,mul_zero] using (u.sub v).scale (f x)⁻¹
      refine ⟨correct B x q,fun i => ?_,?_⟩
      · unfold correct
        simpa only [mul_zero,add_zero] using (hB i).add (hq.scale (point x i))
      intro g hg
      let b := g x * (f x)⁻¹
      have e := eq (fun i => g i - b * f i) (by
        refine ⟨hg.1.sub hf.1 b,?_⟩
        intro i hi
        change g i - b * f i = 0
        by_cases ei : i = x
        · rw [ei,show b * f x = g x by unfold b; rw [mul_assoc,inv_mul_cancel₀ nz,mul_one],sub_self]
        · have ni : i ∉ insert x t := by simp [ei,hi]
          rw [hg.2 i ni,hf.2 i ni,mul_zero,sub_zero])
      rw [subtract,subtract] at e
      funext k s
      have ee := congrFun (congrFun e k) s
      dsimp only [b] at ee
      rw [correction]
      dsimp only [q]
      linarith only [ee]
    · refine ⟨B,hB,fun f hf => eq f ⟨hf.1,?_⟩⟩
      intro i hi
      by_cases ei : i = x
      · subst i
        exact Classical.byContradiction fun z => h ⟨f,hf,z⟩
      · exact hf.2 i (by simp [ei,hi])


end
end HeapBounds.Inventory.Routed


#print axioms HeapBounds.Inventory.Routed.projection
