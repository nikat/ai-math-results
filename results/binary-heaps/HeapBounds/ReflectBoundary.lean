import HeapBounds.ReflectSixProof
import HeapBounds.BoundaryPrices

/-! Align concrete prices with the two child laws. Constants such as
the formation charge can be removed separately on either side. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation Concrete Boundary Guard Guard.Law
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def Aligned (f g : Price) := ∀ w, f w - f [] = g w - g []

theorem Aligned.of_eq {f g : Price} (h : f = g) : Aligned f g := fun _ => by rw [h]

theorem Aligned.eval_eq {f g : Price} (h : Aligned f g)
    {d : Law Guard.Word} (z : mass d = 0) : eval d f = eval d g := by
  have e : f = fun w => g w + (f [] - g []) := by
    funext w
    linarith only [h w]
  rw [e,eval_add,eval_const,z,zero_mul,add_zero]

def Paired {n v c p : ℕ} (a : Level n v c p) (ne : IsEmpty a.Pending)
    (d : Concrete.Dist a.Pair) (f g : Price) :=
  Aligned (a.selectedPrice ne d false) f ∧ Aligned (a.selectedPrice ne d true) g

theorem Paired.price {n v c p : ℕ} {a : Level n v c p} {ne : IsEmpty a.Pending}
    {d : Concrete.Dist a.Pair} {f g : Price} (h : Paired a ne d f g) (hn : 1 < n)
    (k : ℕ) (s : Phase) :
    projected k s a ne d = priceChange n s (Level.table k) f g := by
  obtain ⟨l,r,u⟩ := marginal_prices hn s (Level.table k)
  rw [u,projected,h.1.eval_eq l,h.2.eval_eq r]

theorem concrete_formation6 :
    raw kernels.g6 =
    835274386110830744461341724767204358165261938709866923 /
    2789157380067616801121370341318543538193986928771072000 +
    g6l.value (charges .oriented).price + g6r.value (charges .directed).price := by
  have pair : Paired layer5 sealed5 guard6 (charges .oriented).price (charges .directed).price :=
    ⟨.of_eq guard_left,.of_eq guard_right⟩
  exact six.1.trans ((pair.price (by decide) 6 .formation).trans (formation6 (charges .oriented).price (charges .directed).price))

end
end HeapBounds.TermCheck.PrefixData.Reflect
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.concrete_formation6
