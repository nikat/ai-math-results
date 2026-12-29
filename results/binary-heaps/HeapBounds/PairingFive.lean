import HeapBounds.PairingFilter
import HeapBounds.PairingPrice

/-! Normalized input laws for all three pools at height six. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Truncation Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option Elab.async false

variable {α : Type} [Fintype α] [LinearOrder α]

open Boundary hiding u
open Pricing Parents
attribute [local instance] Routed.states
set_option linter.concreteInstances false

def highClass := law63.given highPrefix

variable [LinearOrder layer5.S] {A : Batch layer5.S} (b : ∀ k s, total A k s ≤ 2^k/32)
  (h : Law A (law63.map normal63) (1/2))
include h

theorem atFive : (five A b).Inputs (classX.map normal63) (highClass.map normal63)
    (classZ.map normal63) (pool5.map normal63) (x*(1/2)) (y*(1/2)) (z*(1/2)) (v*(1/2)) := by
  have hx : 0 < x := supply.1.trans supply.2.1
  have hz : 0 < z := by norm_num [z]
  have X (i : layer5.S) : scoreX (normal63 i) = scoreX i := by
    rw [scoreX,scoreX,← free_eq (normalized63 i),← score_sixty (normalized63 i)]
  have Y (i : layer5.S) : highPrefix (normal63 i) = highPrefix i := (prefix_eq (normalized63 i)).symm
  have Z (i : layer5.S) : scoreZ (normal63 i) = scoreZ i := by
    rw [scoreZ,scoreZ,← free_eq (normalized63 i),← score_sixty (normalized63 i)]
  have V (i : layer5.S) : scoreV (normal63 i) = scoreV i := by
    rw [scoreV,scoreV,← free_eq (normalized63 i),← score_sixty (normalized63 i)]
  exact ⟨filtered scoreX X x scoreX_probability hx h,
    filtered (α:=layer5.S) highPrefix Y y inventory_t_y.2 supply.1 h,
    filtered scoreZ Z z scoreZ_probability hz h,
    filtered scoreV V v scoreV_probability supply.2.2.1 h,
    mul_lt_mul_of_pos_right supply.2.1 (by norm_num),
    mul_pos supply.1 (by norm_num),by positivity,mul_pos supply.2.2.1 (by norm_num)⟩

theorem remaining : Law (five A b).active (left5.map normal63) (u*(1/2)) := by
  apply (atFive b h).active
  intro f
  let r := classX.eval (fun x => f (normal63 x))
  let s := classZ.eval (fun x => f (normal63 x))
  change (x * (1/2) - y * (1/2)) * r + z * (1/2) * s =
    u * (1/2) * ((x-y)/u * r + (1-(x-y)/u)*s)
  have hu : u ≠ 0 := by norm_num [u,x,y,z]
  field_simp
  unfold u
  ring

end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.atFive
#print axioms HeapBounds.Inventory.Pairing.remaining
