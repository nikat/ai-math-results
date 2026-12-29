import HeapBounds.PairingLaw

/-! The first comparison chooses the orientation of an ordinary
merge. Both orientations contribute to the product law even when
the scheduled slots themselves are in triangular order. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Truncation Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option Elab.async false

variable {α : Type} [Fintype α] [LinearOrder α]

inductive Kind where
  | designated
  | left
  | keep
  | free
  deriving DecidableEq

namespace Plan
variable (p : Plan α) (k : ℕ) (s : Sample k)

def kind : (p.deck k s).Slots → Kind
  | .inr _ => .free
  | .inl t => if t.1.1 then .designated else
      if t.2.val < half k s p.active t.1.2.1 t.1.2.2 then .left else .keep

def halfPrice (f : α → α → ℝ) (i j : α) := (f i j + f j i) / 2

theorem ordinary (A : Batch α) (f : α → α → ℝ) :
    (∑ i, ∑ j, (half k s A i j : ℝ) * (32 * halfPrice f i j)) / (2:ℝ)^k =
      (1/2) * charge true A A f k s := by
  let g := fun i j => (half k s A i j : ℝ) * (16 * f i j)
  let r := fun i j => (half k s A i j : ℝ) * (16 * f j i)
  have eq (i j) : (half k s A i j : ℝ) * (32 * halfPrice f i j) = g i j + r i j := by
    unfold g r halfPrice
    ring
  simp only [eq,sum_add_distrib]
  rw [sum_comm (f:=r),← sum_add_distrib]
  simp only [div_eq_mul_inv,charge,norm,units,← sum_add_distrib,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← reflect]
  unfold g r
  push_cast
  ring

theorem parts (a b : ℕ) (r u : ℝ) :
    (∑ j : Fin (a+b), if j.val < a then r else u) = (a:ℝ)*r + (b:ℝ)*u := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < a then r else u),sum_range_add]
  rw [sum_congr (s₁:=range a) (g:=fun _ => r) rfl
    (fun j hj => ite_eq_left (mem_range.mp hj))]
  simp

def predicted (g l w : α → α → ℝ) : Count := fun K σ =>
  charge false p.first p.second g K σ + (1/2) * charge true p.active p.active l K σ +
    (1/2) * charge true p.keep p.keep w K σ

def quote (g l w : α → α → ℝ) (t : (p.deck k s).Main) : ℝ :=
  let i := t.1.2.1
  let j := t.1.2.2
  if t.1.1 then g i j else if t.2.val < half k s p.active i j then halfPrice l i j else
    halfPrice w i j

theorem ticket (g l w : α → α → ℝ) (i j : α) :
    (∑ u : Fin ((p.deck k s).quota false i j), 32 * p.quote k s g l w ⟨(false,i,j),u⟩) =
      (half k s p.active i j : ℝ) * (32 * halfPrice l i j) +
        (half k s p.keep i j : ℝ) * (32 * halfPrice w i j) := by
  simp only [quote,Bool.false_eq_true,ite_false,mul_ite]
  exact parts _ _ _ _

theorem invoice (g l w : α → α → ℝ) :
    (∑ t : (p.deck k s).Main, 32 * p.quote k s g l w t) / (2:ℝ)^k =
      p.predicted g l w k s := by
  rw [Fintype.sum_sigma,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fintype.sum_prod_type,ticket,sum_add_distrib]
  rw [add_div,add_div,ordinary,ordinary,predicted,add_assoc]
  refine congrArg₂ (· + ·) ?_ rfl
  simp only [quote,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    div_eq_mul_inv,sum_mul,charge,norm,units]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change (matrix false p.first p.second i j k s : ℝ) * (32 * g i j) * ((2:ℝ)^k)⁻¹ = _
  ring

end Plan

end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Plan.invoice
