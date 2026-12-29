import HeapBounds.SortingQuota
import HeapBounds.SortingFinal

/-! The ordinary first root comparison randomizes orientation. The
average over its two sides converts a triangular table back into
the symmetric ordered table, including diagonal entries. -/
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

def rate (f : Join.Input → ℝ) (b : Bool) (i j : State) :=
  if b then f (asPair i j) else (f (.inr (i,j)) + f (.inr (j,i))) / 2

theorem rate_eq {f : Join.Input → ℝ} (hf : Stable f) (b : Bool) (i j : State) :
    rate f b (normal i) (normal j) = rate f b i j := by
  simp only [rate,hf.1,hf.2]

theorem rate_bound {f : Join.Input → ℝ} {B : ℝ} (hb : ∀ t, |f t| ≤ B)
    (b : Bool) (i j : State) : |rate f b i j| ≤ B := by
  unfold rate
  split
  · exact hb _
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le (f (.inr (i,j))) (f (.inr (j,i))),hb (.inr (i,j)),hb (.inr (j,i))]

variable [LinearOrder State] (p : Parents) (k : ℕ) (s : Sample k)

abbrev lot := p.cuts.deck k s

theorem ordinary_bill (f : Join.Input → ℝ) :
    (∑ i, ∑ j, (p.cuts.strictPair k s i j : ℝ) * (64 * rate f false i j)) / (2:ℝ)^k =
      charge true p.cuts.rest p.cuts.rest (fun i j => f (.inr (i,j))) k s := by
  let g := fun i j => (p.cuts.strictPair k s i j : ℝ) * (32 * f (.inr (i,j)))
  let r := fun i j => (p.cuts.strictPair k s i j : ℝ) * (32 * f (.inr (j,i)))
  have eq (i j) : (p.cuts.strictPair k s i j : ℝ) * (64 * rate f false i j) =
      g i j + r i j := by
    simp only [rate,Bool.false_eq_true,ite_false,g,r]
    ring
  simp only [eq,sum_add_distrib]
  rw [sum_comm (f:=r),← sum_add_distrib]
  simp only [div_eq_mul_inv,sum_mul,charge,norm,units,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← p.cuts.ordinary_total]
  unfold g r
  push_cast
  ring

theorem main_bill (f : Join.Input → ℝ) :
    (∑ t : (p.lot k s).Main, 64 * rate f t.1.1 t.1.2.1 t.1.2.2) / (2:ℝ)^k =
      p.principal f k s := by
  rw [Fintype.sum_sigma,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [add_div,principal,← p.ordinary_bill]
  refine congrArg₂ (· + ·) ?_ rfl
  simp only [div_eq_mul_inv,sum_mul,charge,norm,units,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change (matrix false p.cuts.first p.cuts.second i j k s : ℝ) *
    (64 * f (asPair i j)) * ((2:ℝ)^k)⁻¹ = _
  ring

theorem residual_count : Fintype.card (p.lot k s).Loose = p.residue k s := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp only [lot,Candidates.deck,sum_add_distrib,residue,total]

end Parents

end
end HeapBounds.Inventory.Lower.Sorting


#print axioms HeapBounds.Inventory.Lower.Sorting.Parents.main_bill
