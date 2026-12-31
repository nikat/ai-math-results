import MSSC.PackJoinMask

/-! Bit identities for one side of the join. -/
namespace MSSC.Edition2.Masks.Join
open MSSC.Edition2.Suffix

variable {n d k x y u : Nat}

theorem off (a : Nat) (hu : u < n) : cell (flip n a) u = 1-cell a u :=
  by have := flip_bit a hu;omega

theorem left_union (sub : Sub n x (vacant n d k)) :
    Union n (common d k) x (first d k x) := by
  apply Apart.sum
  intro u hu
  have p := sub u hu
  simp only [common,vacant,and_bit,off _ hu] at p ⊢
  rcases binary d u with a|a <;> rcases binary k u with b|b <;>
    simp only [a,b] at p ⊢ <;> omega

theorem other_union (sub : Sub n x (vacant n d k)) :
    Union n (common d k) (vacant n d k ^^^ x) (other n d k x) :=
  left_union fun u hu => by have := sub.difference u hu;omega

theorem right_union (sub : Sub n y (mobile n d k)) :
    Union n (fixed n d k) y (second n d k y) := by
  apply Apart.sum
  intro u hu
  have p := sub u hu
  simp only [fixed,mobile,and_bit,off _ hu] at p ⊢
  rcases binary d u with a|a <;> rcases binary k u with b|b <;>
    simp only [a,b] at p ⊢ <;> omega

theorem left_bits (sub : Sub n x (vacant n d k)) (hu : u < n) :
    if cell d u = 1 then
      cell (first d k x) u = cell k u ∧ cell (other n d k x) u = cell k u ∧ cell x u = 0
    else
      cell (first d k x) u = cell x u ∧
      cell (first d k x) u + cell (other n d k x) u + cell k u = 1 := by
  have a := left_union sub u hu
  have b := other_union sub u hu
  have c := sub.difference u hu
  rw [show cell (common d k) u = _ from and_bit ..] at a b
  rw [show cell (vacant n d k) u = _ from and_bit ..,off _ hu,off _ hu] at c
  rcases binary d u with t|t <;> rcases binary k u with k'|k' <;>
    simp [t,k'] at a b c ⊢ <;> omega

theorem right_bits (sub : Sub n y (mobile n d k)) (hu : u < n) :
    if cell d u = 1 then
      cell (second n d k y) u = cell y u ∧ cell y u + cell k u ≤ 1 ∧ cell (common d k) u = cell k u
    else
      cell (second n d k y) u = cell k u ∧ cell y u = 0 ∧ cell (common d k) u = 0 := by
  have a := right_union sub u hu
  have b := sub u hu
  simp only [fixed,mobile,common,and_bit,off _ hu] at a b ⊢
  rcases binary d u with t|t <;> rcases binary k u with k'|k' <;>
    simp [t,k'] at a b ⊢ <;> omega

theorem left_ok (sub : Sub n x (vacant n d k)) :
    Left n d (first d k x) (other n d k x) := by
  intro u hu
  have a := left_bits sub hu
  split at a <;> split <;> omega

theorem right_ok (sub : Sub n y (mobile n d k)) :
    Right n d (second n d k y) (common d k) := by
  intro u hu
  have a := right_bits sub hu
  rw [change,and_bit,off _ hu]
  rcases binary d u with p|p <;> simp [p] at a ⊢ <;>
    omega

end MSSC.Edition2.Masks.Join
