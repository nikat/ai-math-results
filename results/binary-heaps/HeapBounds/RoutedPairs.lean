import HeapBounds.RoutedBills

/-! A selected pair need not have a product law. For any price satisfying
the rectangular identity, the two empirical marginals determine its bill. -/
namespace HeapBounds.Inventory.Routed
open Truncation Truncation.Routing Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option Elab.async false


open Lower.Sorting (point)
variable {α : Type} [Fintype α]
abbrev Joint (α : Type) := α × α → Count
def left (A : Joint α) (x : α) : Count := fun k s => ∑ y, A (x,y) k s
def right (A : Joint α) (y : α) : Count := fun k s => ∑ x, A (x,y) k s

def Rectangle (p : α × α → ℕ → ℝ) :=
  ∀ x y b k, p (x,y) k = p (x,b) k + (p (b,y) k - p (b,b) k)

def split (b : α) (p : α × α → ℕ → ℝ) : α ⊕ α → ℕ → ℝ
  | .inl x => p (x,b)
  | .inr y => fun k => p (b,y) k - p (b,b) k

theorem split_bill (A : Joint α) {p : α × α → ℕ → ℝ} (a : Rectangle p)
    (b : α) (k : ℕ) :
    bill A p k = bill (Sum.elim (left A) (right A)) (split b p) k := by
  unfold bill
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  have le (x) : avg (left A x k) = ∑ y, avg (A (x,y) k) := avg_sum (fun y => A (x,y) k)
  have ri (y) : avg (right A y k) = ∑ x, avg (A (x,y) k) := avg_sum (fun x => A (x,y) k)
  simp only [Sum.elim_inl,Sum.elim_inr,split,le,ri,sum_mul]
  rw [sum_comm (f:=fun y x => avg (A (x,y) k) * (p (b,y) k-p (b,b) k)),← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by rw [a x y b k,mul_add]

variable [DecidableEq α]
def Marginals (A : Joint α) (d : Concrete.Dist (α × α)) (r : ℝ) :=
  Follows (left A) (d.map Prod.fst) r ∧ Follows (right A) (d.map Prod.snd) r

def rate (d : Concrete.Dist (α × α)) (r : ℝ) : α ⊕ α → ℝ
  | .inl x => r * (d.map Prod.fst).eval (point x)
  | .inr y => r * (d.map Prod.snd).eval (point y)

theorem split_price (d : Concrete.Dist (α × α)) (r : ℝ)
    {p : α × α → ℕ → ℝ} (a : Rectangle p) (b : α) (k : ℕ) :
    (∑ i, rate d r i * split b p i k) = r * d.eval (fun t => p t k) := by
  rw [Fintype.sum_sum_type]
  simp only [rate,split]
  rw [total (d.map Prod.fst) r (fun x => p (x,b) k),
      total (d.map Prod.snd) r (fun y => p (b,y) k-p (b,b) k),← mul_add]
  change r * (d.eval (fun t => p (t.1,b) k) +
    d.eval (fun t => p (b,t.2) k - p (b,b) k)) = _
  rw [← Dist.add]
  exact congrArg (fun f => r * d.eval f) (funext fun t => (a t.1 t.2 b k).symm)

def paired (A : Joint α) (d : Concrete.Dist (α × α)) (r : ℝ) (b : α)
    (p : α × α → ℕ → ℝ) (a : Rectangle p) (f : Marginals A d r)
    (B : ℝ) (hb : 0 ≤ B) (hp : ∀ i k, |p i k| ≤ B)
    {actual ideal : ℕ → ℝ} (pool : Count) (m : ℝ)
    (h : ∀ᶠ k in atTop, actual k = bill A p k)
    (e : ∀ᶠ k in atTop, ideal (k-1) = r * d.eval (fun i => p i k)) :
    Mix actual ideal pool m := by
  refine assemble (Sum.elim (left A) (right A)) (rate d r) (split b p) ?_
    (B+B) (add_nonneg hb hb) ?_ (fun _ => 0) pool m ?_ ?_
  · rintro (x|y)
    · exact f.1 x
    · exact f.2 y
  · rintro (x|y) k
    · exact (hp (x,b) k).trans (le_add_of_nonneg_right hb)
    · exact (abs_sub _ _).trans (add_le_add (hp (b,y) k) (hp (b,b) k))
  · filter_upwards [h] with k hk
    rw [hk,zero_add,split_bill A a b]
  · filter_upwards [e] with k hk
    rw [hk,zero_add,split_price d r a b]

end
end HeapBounds.Inventory.Routed
