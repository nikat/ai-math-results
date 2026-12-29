import HeapBounds.Outcome
import HeapBounds.Inserts

/-! # The fifteen-key identity, with no local hypotheses

First condition the indicator of an observation on the winning side.
Sum over the insertion position and over the choice of slots for the
winning seven. The two remaining sums are the rank moments of the winner
and the number of losing blocks with the prescribed marks. -/
namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open HeapBounds.Seven Finset
open scoped Classical
noncomputable section

open HeapBounds.Seven.Path

def indicator (m l : Marks) (f : Bool) (e : Rise) (w u : Ranks 7)
    (s : Slots) (x : Fin 15) : ℕ :=
  if marks (sevenBlock w) = m ∧ winner (sevenBlock w) = f then
    (if marks (sevenBlock u) = l then 1 else 0) *
    (if climbAt s (leafIndex w) x = e then 1 else 0)
  else 0

theorem indicator_sum (m l : Marks) (f : Bool) (e : Rise) :
    (∑ w, ∑ u, ∑ s, ∑ x, indicator m l f e w u s x) =
      n table (encodeFlags l) * 1716 * slotCount table (encodeFlags m) f (encodeRise e) := by
  simp only [indicator,sum_ite_irrel,sum_const_zero,← mul_sum,insertions,
    ← sum_mul,all_marks]
  rw [← slot_sum,mul_sum,family,sum_filter]
  apply sum_congr rfl
  intro w _
  split <;> simp [mul_assoc]

theorem indicator_eq (a b : Marks) (l r f : Bool) (e : Rise)
    (w u : Ranks 7) (s : Slots) (x : Fin 15) :
    (if view (deal (l,w,u,s,x)) = (a,b,⟨r,f,e⟩) then 1 else 0 : ℕ) =
      if l = r then indicator (if r then a else b) (if r then b else a) f e w u s x else 0 := by
  rw [deal_view]
  cases l <;> cases r <;>
    simp [indicator,ite_and,mul_ite]
  all_goals split_ifs <;> rfl

/-- Counting the actual observations over all 15! permutations. -/
theorem cardinalities : Cardinalities := by
  rintro ⟨a,b,l,f,e⟩
  rw [← Equiv.sum_comp deal (fun q => if view q = (a,b,⟨l,f,e⟩) then 1 else 0 : Ranks 15 → ℕ)]
  simp only [Fintype.sum_prod_type,indicator_eq,sum_ite_irrel,sum_const_zero]
  rw [sum_ite_eq',ite_eq_left (mem_univ l),indicator_sum]
  cases l <;> rfl

theorem balance : Balance := balance_of_counts (grouping_of_cardinalities cardinalities).counts
theorem fresh : Fresh rows := fresh_of_cardinalities cardinalities
def actualReady : Ready := readyOfCardinalities cardinalities

theorem actual_matching :
    Forecast actualReady.left13 (9998/39375) ∧ Forecast actualReady.left18 (8752/39375) ∧
    Forecast actualReady.mixed (8752/39375) ∧ Forecast actualReady.pair13 (623/39375) ∧
    Forecast actualReady.use13 0 ∧
    Forecast (fun k σ => actualReady.left18 k σ - actualReady.mixed k σ) 0 ∧
    Forecast (fun k σ => actualReady.others k σ - actualReady.first k σ) 0 :=
  actualReady.matching


end
end HeapBounds.Inventory.Lower.Fifteen.Allocation
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.cardinalities
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.fresh
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.actual_matching
