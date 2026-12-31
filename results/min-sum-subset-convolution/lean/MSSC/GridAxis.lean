import MSSC.GridImage

/-! The prepared input axes supply the signed keys of both streams.
The area bound for those arrays also covers their base registers. -/
namespace MSSC.RAM.Flow.GridK
open Covering

variable {H W n β k q L p d : Nat} {f g t : Table n} {ρ : Roles} {m : Mem}
  (h : AxisK.Prepared β k q f g t ρ m) (hk : k ≤ β)

include h hk

theorem xy_bound (i : Index n) :
    (AxisK.X β k f g t ρ i).natAbs ≤ 2^(AxisK.digits n β q) ∧
    (AxisK.Y β k f g t ρ i).natAbs ≤ 2^(AxisK.digits n β q) := by
  have ht := AxisK.minima_bound h.scaled hk
  rw [h.height] at ht
  have le : 2^(n+β+6) ≤ 2^(AxisK.digits n β q) :=
    Nat.pow_le_pow_right (by decide) (by unfold AxisK.digits; omega)
  exact ⟨Nat.le_trans (AxisK.shiftedX_bound f g hk ht ρ i) le,
    Nat.le_trans (AxisK.shiftedY_bound f g hk ht ρ i) le⟩

theorem x_bound (i : Index n) : (AxisK.X β k f g t ρ i).natAbs ≤ 2^(AxisK.digits n β q) :=
  (xy_bound h hk i).1

theorem y_bound (i : Index n) : (AxisK.Y β k f g t ρ i).natAbs ≤ 2^(AxisK.digits n β q) :=
  (xy_bound h hk i).2

theorem point_sound {P : List (HistK.Point p d)} (len : P.length ≤ 2^L)
    (weights : ∀ x ∈ P, x.2.2 = 1)
    (keys : ∀ x ∈ P, ∃ i, x.2.1 = AxisK.X β k f g t ρ i ∨ x.2.1 = AxisK.Y β k f g t ρ i) :
    HistK.Sound L (AxisK.digits n β q) P := by
  refine ⟨len,?_,?_⟩
  · intro x hx
    obtain ⟨i,left|right⟩ := keys x hx
    · rw [left]; exact x_bound h hk i
    · rw [right]; exact y_bound h hk i
  · intro x hx
    rw [weights x hx]
    exact Nat.two_pow_pos _

omit hk in
theorem header_data (last : Addr H W (135*2^n)) (bits : AxisK.digits n β q+4 ≤ W) :
    ∀ j, j = 32 ∨ 40 ≤ j ∧ j ≤ 42 → Data W (m j) := by
  intro j hj
  have cases : j = 32 ∨ j = 40 ∨ j = 41 ∨ j = 42 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · rw [h.head.bits]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self _) 2) (by omega)
  · rw [h.head.x]; exact (last.down (by omega)).data
  · rw [h.head.y]; exact (last.down (by omega)).data
  · rw [h.head.z]; exact (last.down (by omega)).data

end MSSC.RAM.Flow.GridK
