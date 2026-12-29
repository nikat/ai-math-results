import HeapBounds.SortingBills

/-! The scheduled slots give the precise predictable price even
before taking expectations. The spare slots are paired ordinarily. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

open Truncation Truncation.Concrete Boundary
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

namespace Parents

namespace Tickets
variable [DecidableEq State] (d : Deck State) {ι : Type} [Fintype ι] (rows : ι → State)
    (h : d.Fits rows) (he : Even (Fintype.card ι))

def marked : d.Slots → Bool
  | .inl t => t.1.1
  | .inr _ => false

def bill (f : Join.Input → ℝ) (t : d.Slots) : ℝ :=
  rate f (marked d t) (rows (d.arrange rows h he (t,true)))
    (rows (d.arrange rows h he (t,false)))

theorem primary (f : Join.Input → ℝ) (t : d.Main) :
    bill d rows h he f (.inl t) = rate f t.1.1 t.1.2.1 t.1.2.2 := by
  rw [bill,(d.arranged rows h he t).1,(d.arranged rows h he t).2]
  rfl

def endPrice (f : Join.Input → ℝ) (j : ℕ) : ℝ :=
  if e : j < Fintype.card d.Loose / 2 then
    2 * bill d rows h he f (.inr ⟨j,e⟩)
  else 0

theorem end_small {f : Join.Input → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (u : ∀ t, |f t| ≤ B) (j : ℕ) : |endPrice d rows h he f j| ≤ 2*B := by
  unfold endPrice
  split
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (rate_bound u _ _ _) (by norm_num)
  · rw [abs_zero]
    positivity

theorem tail_bill (f : Join.Input → ℝ) :
    (∑ t : d.Last, 64 * bill d rows h he f (.inr t)) =
      ∑ j ∈ range (Fintype.card d.Loose), 32 * endPrice d rows h he f j := by
  rw [sum_fin_eq_sum_range]
  refine Eq.trans ?_ (sum_subset (s₁:=range (Fintype.card d.Loose / 2))
    (range_mono (Nat.div_le_self _ _)) ?_)
  · apply sum_congr rfl
    intro j hj
    rw [dite_eq_left (mem_range.mp hj),endPrice,dite_eq_left (mem_range.mp hj)]
    ring
  · intro j _ hj
    rw [endPrice,dite_eq_right (show ¬ j < Fintype.card d.Loose / 2 from fun x => hj (mem_range.mpr x)),mul_zero]

end Tickets

open Tickets

variable [LinearOrder State] (p : Parents) (k : ℕ) (s : Sample k)
    {ι : Type} [Fintype ι] (rows : ι → State)
    (h : (p.lot k s).Fits rows) (he : Even (Fintype.card ι))

theorem guarded_slot (t : (p.lot k s).Slots)
    (on : marked (p.lot k s) t = true) :
    left31 (rows ((p.lot k s).arrange rows h he (t,true))) = true ∧
    right31 (rows ((p.lot k s).arrange rows h he (t,false))) = true := by
  rcases t with u|u
  · rw [((p.lot k s).arranged rows h he u).1,((p.lot k s).arranged rows h he u).2]
    have e : u.1.1 = true := on
    apply p.cuts.guarded k s
    rw [← e]
    exact lt_of_le_of_lt (Nat.zero_le u.2.val) u.2.isLt
  · cases on

theorem full_bill (f : Join.Input → ℝ) :
    (∑ t, 64 * bill (p.lot k s) rows h he f t) / (2:ℝ)^k =
      p.principal f k s +
      (∑ j ∈ range (p.residue k s), 32 * endPrice (p.lot k s) rows h he f j) / (2:ℝ)^k := by
  rw [Fintype.sum_sum_type,add_div,tail_bill,p.residual_count]
  simp only [primary,p.main_bill]

end Parents

end
end HeapBounds.Inventory.Lower.Sorting


#print axioms HeapBounds.Inventory.Lower.Sorting.Parents.full_bill
