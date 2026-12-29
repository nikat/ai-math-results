import HeapBounds.PairingPrice
import HeapBounds.PartnerBijection

/-! Demand for physical copies is indexed by both the word and the
role of the copy. A retired copy cannot be used for an active slot
merely because its mark matches the slot. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Finset
open HeldSites.Calendar.Matching (frequency frequency_eq)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000
set_option Elab.async false
variable {α : Type} [Fintype α] [LinearOrder α]


inductive Role where
  | left | right | keep | retired
  deriving DecidableEq

abbrev Tag (α : Type) := Role × α

namespace Plan

variable (p : Plan α) (k : ℕ) (s : Sample k)

def demand (u : (p.deck k s).Main × Bool) : Tag α :=
  let i := u.1.1.2.1
  let j := u.1.1.2.2
  let b := u.2
  let r := if u.1.1.1 then (if b then Role.left else Role.right)
    else if u.1.2.val < half k s p.active i j then Role.left else Role.keep
  (r,if b then i else j)

theorem portions (a b r u : ℕ) :
    (∑ j : Fin (a+b), if j.val < a then r else u) = a*r + b*u := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < a then r else u),sum_range_add]
  rw [sum_congr (s₁:=range a) (g:=fun _ => r) rfl
    (fun j hj => ite_eq_left (mem_range.mp hj))]
  simp

theorem role_quota (f : Tag α → ℕ) (i j : α) :
    (∑ t : Fin ((p.deck k s).quota false i j), ∑ b : Bool,
      f (p.demand k s (⟨(false,i,j),t⟩,b))) =
      half k s p.active i j * (f (.left,i) + f (.left,j)) +
      half k s p.keep i j * (f (.keep,i) + f (.keep,j)) := by
  simp only [demand,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true]
  have a (t : Fin ((p.deck k s).quota false i j)) :
      f ((if t.val < half k s p.active i j then Role.left else Role.keep),i) +
      f ((if t.val < half k s p.active i j then Role.left else Role.keep),j) =
      if t.val < half k s p.active i j then f (.left,i) + f (.left,j)
      else f (.keep,i) + f (.keep,j) := by split <;> rfl
  simp only [a]
  exact portions _ _ _ _

theorem half_total (A : Batch α) (f : α → ℕ) :
    (∑ i, ∑ j, half k s A i j * (f i + f j)) = ∑ i, row true A A i k s * f i := by
  simp only [mul_add,sum_add_distrib]
  rw [sum_comm (f:=fun i j => half k s A i j * f j),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [row,sum_mul,← sum_add_distrib,← add_mul,reflect]

theorem marked_total (f g : α → ℕ) :
    (∑ i, ∑ j, matrix false p.first p.second i j k s * (f i + g j)) =
      (∑ i, row false p.first p.second i k s * f i) +
      ∑ j, row false p.second p.first j k s * g j := by
  simp only [mul_add,sum_add_distrib,row,sum_mul]
  rw [sum_comm (f:=fun i j => matrix false p.first p.second i j k s * g j)]
  congr 1
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [transpose _ _ p.balanced]

theorem count_by_role (f : Tag α → ℕ) :
    (∑ x, f (p.demand k s x)) =
      ((∑ i, row false p.first p.second i k s * f (.left,i)) +
       ∑ i, row false p.second p.first i k s * f (.right,i)) +
      ((∑ i, row true p.active p.active i k s * f (.left,i)) +
       ∑ i, row true p.keep p.keep i k s * f (.keep,i)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_sigma,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fintype.sum_prod_type,role_quota]
  have a (i j : α) :
      (∑ t : Fin ((p.deck k s).quota true i j), ∑ b : Bool,
        f (p.demand k s (⟨(true,i,j),t⟩,b))) =
        matrix false p.first p.second i j k s * (f (.left,i) + f (.right,j)) := by
    simp only [demand,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,sum_const,
      card_univ,Fintype.card_fin,smul_eq_mul]
    rfl
  simp only [a,sum_add_distrib]
  rw [marked_total p k s (fun i => f (.left,i)) (fun i => f (.right,i)),
      half_total k s p.active (fun i => f (.left,i)), half_total k s p.keep (fun i => f (.keep,i))]

end Plan
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Plan.count_by_role
