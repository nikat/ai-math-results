import HeapBounds.Cardinalities
import HeapBounds.Ordered

/-! Positions of the winning seven below the maximum, before inserting the free key. -/
namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open HeapBounds.Seven Finset
open scoped Classical
noncomputable section

abbrev Slots := {s : Finset (Fin 13) // s.card = 6}

def pos (s : Slots) (j : Fin 6) : Fin 13 := s.1.orderEmbOfFin s.2 j

theorem slots_card : Fintype.card Slots = 1716 := by
  unfold Slots
  rw [Fintype.card_finset_len, Fintype.card_fin]
  decide

def sevenBlock (w : Ranks 7) := build (array w)

theorem sevenShape (w : Ranks 7) :
    (sevenBlock w).root = 6 ∧ (Seven.Path.selected (sevenBlock w)).root = 5 ∧
    1 ≤ Seven.Path.leaf (sevenBlock w) ∧ Seven.Path.leaf (sevenBlock w) ≤ 4 := by
  have h := List.all_eq_true.mp Seven.Path.paths (array w) (array_mem w)
  simpa only [Seven.Path.shapeCheck,sevenBlock,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,and_assoc] using h

def leafIndex (w : Ranks 7) : Fin 6 :=
  ⟨Seven.Path.leaf (sevenBlock w),by have := (sevenShape w).2.2.2; omega⟩

theorem leafIndex_val (w : Ranks 7) :
    (leafIndex w).val = Seven.Path.leaf (sevenBlock w) := rfl

def climbAt (s : Slots) (j : Fin 6) (x : Fin 15) : Rise :=
  if x.val > 13 then .seven
  else if x.val > (pos s 5).val then .three
  else if x.val > (pos s j).val then .leaf else .none

end
end HeapBounds.Inventory.Lower.Fifteen.Allocation
