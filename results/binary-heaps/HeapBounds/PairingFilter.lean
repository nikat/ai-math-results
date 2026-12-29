import HeapBounds.PairingLaw
import HeapBounds.SortingTrace

/-! Filter a normalized histogram using a test that is invariant on
each equivalence class. The underlying law need not be invariant. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Truncation Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option Elab.async false

variable {α : Type} [Fintype α] [DecidableEq α]


theorem filtered {A : Batch α} {D : Concrete.Dist α} {m : ℝ} {r : α → α}
    (test : α → Bool) (eq : ∀ i, test (r i) = test i) (q : ℝ)
    (e : D.probability test = q) (hp : 0 < q)
    (h : Law A (D.map r) m) : Law (select A test) ((D.given test).map r) (q*m) := by
  subst q
  intro i
  have val : norm (select A test i) = eval A (fun x => Dist.indicator test x * point i x) := by
    funext k s
    simp [eval,point,select,Dist.indicator,norm,units,ite_div]
  rw [val]
  have g := h.price (fun x => Dist.indicator test x * point i x)
  change Forecast _ (m * D.eval (fun x => Dist.indicator test (r x) * point i (r x))) at g
  simp only [Dist.indicator,eq] at g
  change Forecast _ (D.probability test * m * (D.given test).eval (fun x => point i (r x)))
  rw [mul_comm,← mul_assoc,Dist.given_eval _ _ hp,mul_comm]
  exact g

open Boundary Pricing
attribute [local instance] Routed.states
set_option linter.concreteInstances false

def five (A : Batch layer5.S) (b : ∀ k s, total A k s ≤ 2^k/32) : Plan layer5.S where
  population := A
  left := select A scoreX
  right := select A highPrefix
  extra := select A scoreZ
  keep := select A scoreV
  bound := b
  capacity := by
    intro i k s
    by_cases h : unreserved i = true
    · have h0 : highPrefix i = false := by
        rcases i with t | (⟨u,v⟩|⟨u,v⟩)
        · contradiction
        · rfl
        · rfl
      unfold select scoreX scoreZ scoreV
      simp only [h,h0,Bool.true_and,Bool.false_eq_true,ite_false,decide_eq_true_eq]
      split_ifs <;> omega
    · simp only [select,scoreX,scoreZ,scoreV,Bool.eq_false_iff.mpr h,Bool.false_and,
        Bool.false_eq_true,ite_false,zero_add,add_zero]
      split <;> simp

end
end HeapBounds.Inventory.Pairing
