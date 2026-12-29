import HeapBounds.PairingChain
import HeapBounds.NavDecision

/-! Exposure on an unordered input gives the oriented law. The
high letter gives a directed state without an additional condition. -/
namespace HeapBounds.Inventory.Pairing
open Lower.Sorting Truncation Truncation.Concrete Swap
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

variable {n v c p : ℕ} {a : Level n v c p}

open Upper.Wake

namespace Exposure
variable (a : Level n v c p)

def Plain (D : Concrete.Dist a.Next) :=
  ∀ f g, (∀ x y, f (a.unknown x y) = g (a.unknown x y)) → D.eval f = D.eval g

theorem restricted {D : Concrete.Dist a.Next} {t : a.Next → Bool}
    (hp : 0 < D.probability t) (h : ∀ x, t x = true → a.isU x = true) :
    Plain a (D.given t) := by
  intro f g eq
  apply mul_right_cancel₀ hp.ne'
  rw [Dist.given_eval _ _ hp,Dist.given_eval _ _ hp]
  apply congrArg D.eval
  funext x
  by_cases ht : t x = true
  · have m := h x ht
    rcases x with z | (⟨x,y⟩|⟨x,y⟩)
    · contradiction
    · exact congrArg (_ * ·) (eq x y)
    · contradiction
  · simp [Dist.indicator,ht]

theorem both (D E : Concrete.Dist a.S) :
    Plain a ((D.prod E).map (fun t => a.unknown t.1 t.2)) :=
  fun _ _ h => congrArg (D.prod E).eval (funext fun t => h t.1 t.2)

variable {a} {D : Concrete.Dist a.Next}
theorem Plain.exposed (h : Plain a D) (z : a.Directed) (f : a.Next → ℝ) :
    D.eval (fun u => (expose a u).out.eval f) =
      (a.oriented D z).eval (fun x => f (.inl x)) := by
  let U := D.bind a.exposed
  have ok : U.probability Option.isSome = 1 := by
    rw [← D.const 1]
    apply h (fun t => (a.exposed t).probability Option.isSome)
    intro x y
    change Prob.half.combine 1 1 = 1
    unfold Prob.combine
    ring
  let g : Option a.Directed → ℝ := fun w => f (.inl (w.getD z))
  have e := U.given_eval Option.isSome (by rw [ok]; norm_num) g
  rw [ok,mul_one] at e
  change _ = (U.given Option.isSome).eval g
  rw [e]
  apply h _ (fun t => (a.exposed t).eval (fun j => Dist.indicator Option.isSome j * g j))
  intro x y
  simp only [Level.unknown,expose,Level.exposed,Step.tests,Step.pay,Step.mix,Step.pure,
    Dist.mix,Dist.point,Dist.fair,g,Dist.indicator,Option.isSome_some,Option.getD_some,
    ite_true,one_mul,Level.dir]

theorem Plain.high (h : Plain a D) (A : a.Next → Concrete.Dist a.Next)
    (hA : ∀ x y, A (a.unknown x y) = (a.h true (.u x y)).out)
    (z : a.Directed) (f : a.Next → ℝ) :
    (D.bind A).eval f = (D.bind A).eval (fun x =>
      f (.inl (match x with | .inl t => t | .inr _ => z))) := by
  apply h (fun t => (A t).eval f) (fun t => (A t).eval _)
  intro x y
  rw [hA]
  rfl

end Exposure
end
end HeapBounds.Inventory.Pairing
