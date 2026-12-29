import HeapBounds.SortingTickets

/-! Enumerate all pairs by natural time, with padding after the last
one. The choice of indices uses only the active rows and their labels. -/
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
variable [DecidableEq State] {ι : Type}

abbrev Link (ι : Type) := Bool × (Bool → ι)

def cost (f : Join.Input → ℝ) (v : ι → State) : Option (Link ι) → ℝ
  | none => 0
  | some (b,z) => 64 * rate f b (v (z true)) (v (z false))

variable (d : Deck State) (a : Finset ι) (v : ι → State)
    (h : d.Fits (fun i : a => v i)) (he : Even (Fintype.card a))

def wire (t : d.Slots) : Link ι :=
  (marked d t, fun b => d.arrange (fun i : a => v i) h he (t,b))

def numbered (j : ℕ) : Option (Link ι) :=
  if e : Even (Fintype.card a) then
    if g : j < Fintype.card d.Slots then
      some (wire d a v h e ((Fintype.equivFin _).symm ⟨j,g⟩))
    else none
  else none

theorem only_labels {e : Deck State} {b : Finset ι} {w : ι → State}
    (r : e.Fits (fun i : b => w i)) (hd : d = e) (ha : a = b) (hv : v = w) :
    numbered d a v h = numbered e b w r := by
  subst e b w
  rfl

theorem read {j : ℕ} {r : Link ι} (m : numbered d a v h j = some r) :
    ∃ (e : Even (Fintype.card a)) (t : d.Slots),
      j = (Fintype.equivFin _ t).val ∧ r = wire d a v h e t := by
  unfold numbered at m
  split at m
  · rename_i e
    split at m
    · rename_i g
      exact ⟨e,(Fintype.equivFin _).symm ⟨j,g⟩,by simp,(Option.some.inj m).symm⟩
    · contradiction
  · contradiction

theorem active {j : ℕ} {r : Link ι} (m : numbered d a v h j = some r) (b : Bool) :
    r.2 b ∈ a := by
  obtain ⟨e,t,_,rfl⟩ := read d a v h m
  exact (d.arrange (fun i : a => v i) h e (t,b)).2

theorem unique {i j : ℕ} {r u : Link ι} (m : numbered d a v h i = some r)
    (n : numbered d a v h j = some u) {b c : Bool} (q : r.2 b = u.2 c) : i = j ∧ b = c := by
  obtain ⟨e,t,rfl,rfl⟩ := read d a v h m
  obtain ⟨_,y,rfl,rfl⟩ := read d a v h n
  have z : (t,b) = (y,c) := (d.arrange (fun i : a => v i) h e).injective (Subtype.ext q)
  cases Prod.mk.inj z with
  | intro h₁ h₂ => exact ⟨by rw [h₁],h₂⟩

include he in
theorem complete (x : a) :
    ∃ j r b, j < Fintype.card d.Slots ∧ numbered d a v h j = some r ∧ r.2 b = x.val := by
  obtain ⟨⟨t,b⟩,m⟩ := (d.arrange (fun i : a => v i) h he).surjective x
  refine ⟨(Fintype.equivFin _ t).val,wire d a v h he t,b,(Fintype.equivFin _ t).isLt,?_,?_⟩
  · rw [numbered,dite_eq_left he,dite_eq_left (Fintype.equivFin _ t).isLt]
    simp
  exact congrArg Subtype.val m

include he in
theorem invoice (f : Join.Input → ℝ) {n : ℕ} (hn : Fintype.card d.Slots ≤ n) :
    (∑ i : Fin n, cost f v (numbered d a v h i)) =
      ∑ t, 64 * bill d (fun i : a => v i) h he f t := by
  rw [sum_fin_eq_sum_range,← Equiv.sum_comp (Fintype.equivFin d.Slots).symm,sum_fin_eq_sum_range]
  refine Eq.trans (sum_subset (range_mono hn) ?_).symm ?_
  · intro j _ hj
    have n : ¬ j < Fintype.card d.Slots := fun x => hj (mem_range.mpr x)
    split <;> simp only [numbered,dite_eq_left he,dite_eq_right n,cost]
  apply sum_congr rfl
  intro i hi
  have g := mem_range.mp hi
  rw [dite_eq_left (lt_of_lt_of_le g hn),numbered,dite_eq_left he,dite_eq_left g,
    dite_eq_left g]
  rfl

end Tickets
end Parents

end
end HeapBounds.Inventory.Lower.Sorting
