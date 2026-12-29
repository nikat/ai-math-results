import HeapBounds.NavWaiting
import HeapBounds.PairingPrice

/-! Add labels to intermediate rows, track the exact two-way law,
and separate each active row's ordinary charge from its flag. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


open Inventory Inventory.Pairing

namespace Task
variable {ι α β γ : Type} (a : Task ι α β)

def tag (γ : Type) : Task (γ × ι) (γ × α) (γ × β) where
  before i := a.before i.2
  after y := a.after y.2
  mark y := (y.1,a.mark y.2)
  code i w := a.code i.2 (fun x => w (i.1,x))
  law i := (a.law i.2).map (fun x => (i.1,x))
  fee i := a.fee i.2
  path i v := (a.path i.2 v).bind (X:=fun x w => w (i.1,x)) (fun _ => Path.stop _ _)
  ok i t c w f h := a.ok i.2 t c (fun x => w (i.1,x)) (fun x => f (i.1,x)) (fun x => h (i.1,x))

theorem product_sum (is : List ι) (f : α → ℝ) :
    (a.product is).eval (fun l => (l.map f).sum) = (is.map (fun i => (a.law i).eval f)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [product,Dist.bind,Dist.map,List.map_cons,List.sum_cons]
    simp only [Dist.add,Dist.const,ih]

theorem price_sum (is : List ι) (f : α → ℝ) :
    a.price is + (a.product is).eval (fun l => (l.map f).sum) =
      (is.map (fun i => a.fee i + (a.law i).eval f)).sum := by
  rw [a.product_sum]
  unfold price
  induction is with
  | nil => simp
  | cons i is ih => simp only [List.map_cons,List.sum_cons]; rw [← ih]; ring

end Task

theorem Nav.two (b : Band) (x y : b.a.S) (f : b.a.Next → ℝ) :
    (Nav.combine b.a b.e x y).out.eval f =
      Plan.halfPrice (fun i j => Transition.vacancy b.a b.e i j f) x y := by
  change Prob.half.combine (Transition.vacancy b.a b.e x y f)
    (Transition.vacancy b.a b.e y x f) = _
  simp only [Prob.half,Prob.reciprocal,Prob.combine,Plan.halfPrice]
  push_cast
  ring

variable (b : Band) (P : ∀ r α, b.l.Paths r α b.d) (d : ℕ)

theorem pass_price {γ : Type} (g : γ → b.a.Next → ℝ) (i : γ × Job b) :
    ((pass b P).tag γ).fee i + (((pass b P).tag γ).law i).eval
      (fun t => Layout.corrected b.rise.a b.rise.e (b.k+1) d t.2 + g t.1 t.2) =
    i.2.cost d + Plan.halfPrice (fun x y => Transition.vacancy b.a b.e x y (g i.1))
      (b.l.mark i.2.x.2) (b.l.mark i.2.y.2) := by
  rw [← Nav.two]
  exact i.2.assessed d (g i.1)

#print axioms pass_price
end
end HeapBounds.Upper
