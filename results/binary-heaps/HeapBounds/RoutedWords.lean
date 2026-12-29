import HeapBounds.RoutedProjection

/-! The same signed table works for every height of the whole tree.
It can be selected before the height-dependent words are routed. -/
namespace HeapBounds.Inventory.Routed
open Truncation Truncation.Routing Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option Elab.async false


variable {α : Type} [Fintype α] {A : α → Count} {d : Concrete.Dist α} {r : ℝ}
  {F : α → Pay}

def Observed (A : α → Count) (d : Concrete.Dist α) (r : ℝ) (F : α → Pay) :=
  ∀ w, Good A d r (fun x => F x w)

theorem scan_good {f : α → Routing.Law} (h : ∀ s, Good A d r (fun x => f x s))
    (m : ℕ) (w : Word) (s : State) : Good A d r (fun x => scan m w (f x) s) := by
  induction w generalizing s with
  | nil => exact h s
  | cons a w ih =>
    cases a
    · exact ((ih (s.1,emit s true)).mul (ph m)).add
        (((ih (false,emit s false)).add (ih (true,emit s false))).mul (pl m))
    · exact ih (s.1,emit s true)

theorem Observed.all (h : Observed A d r F) (k n : ℕ) (w : Word) :
    Good A d r (fun i => iter k (F i) n w) := by
  induction n generalizing w with
  | zero => exact h w
  | succ n ih =>
    let v := scan_good (f:=fun x z => iter k (F x) n z.2)
      (fun s => ih s.2) (2^(k+n+1)-1) (false :: w)
    simp only [iter,route,div_eq_inv_mul]
    exact ((v (false,[])).add (v (true,[]))).mul _

variable [DecidableEq α]
theorem Observed.table (h : Observed A d r F) (k : ℕ) :
    ∃ B, Follows B d r ∧ ∀ K,
      bill B (fun i l => iter k (F i) (l-1-k) []) K =
      bill A (fun i l => iter k (F i) (l-1-k) []) K := by
  obtain ⟨B,hb,e⟩ := projection A d r
  refine ⟨B,hb,fun K => ?_⟩
  rw [bill_cost,bill_cost,e _ (h.all k (K-1-k) [])]

open Lower.Sorting (point)

theorem Follows.marginals {B : Joint α} {e : Concrete.Dist (α × α)} (h : Follows B e r) :
    Marginals B e r := by
  constructor
  · intro i
    have a := h.good (fun x => point i x.1)
    unfold Good cost at a
    simp only [Fintype.sum_prod_type] at a
    have eq (k) (s : Sample k) :
        (∑ x, ∑ y, point i x * B (x,y) k s) = left B i k s := by
      simp [point,left]
    simp only [eq] at a
    exact a
  · intro i
    have a := h.good (fun x => point i x.2)
    unfold Good cost at a
    simp only [Fintype.sum_prod_type] at a
    have eq (k) (s : Sample k) :
        (∑ x, ∑ y, point i y * B (x,y) k s) = right B i k s := by
      simp [point,right]
    simp only [eq] at a
    exact a


end
end HeapBounds.Inventory.Routed


#print axioms HeapBounds.Inventory.Routed.Observed.table
