import MSSC.PackJoinSplit

/-! Each generated record has the unique key and binomial choice
from which it was generated. Matching the two sides is equivalent
to the desired donor displacement. -/
namespace MSSC.Edition2.Masks.Join
open MSSC.Edition2.Suffix

variable {n d k x y : Nat}

theorem left_code (hk : k < 2^n) (hx : x < 2^n) (sub : Sub n x (vacant n d k)) :
    keyLeft n d (first d k x) (other n d k x) = k ∧ leftIndex n d (first d k x) = x := by
  constructor
  · apply ext (keyLeft_lt (first_lt hk hx d) (other_lt hk hx d) d) hk
    intro u hu
    have a := left_bits sub hu
    have := binary k u
    simp only [keyLeft,xor_bit,and_bit,off _ hu]
    rcases binary d u with p|p <;> simp [p] at a ⊢ <;> omega
  · apply ext (leftIndex_lt (first_lt hk hx d) d) hx
    intro u hu
    have a := left_bits sub hu
    rw [leftIndex,and_bit,off _ hu]
    rcases binary d u with p|p <;> simp [p] at a ⊢ <;> omega

theorem right_code (hk : k < 2^n) (hy : y < 2^n) (sub : Sub n y (mobile n d k)) :
    keyRight n d (second n d k y) (common d k) = k ∧ rightIndex d (second n d k y) = y := by
  constructor
  · apply ext (keyRight_lt (second_lt hk hy d) (common_lt hk d) d) hk
    intro u hu
    have a := right_bits sub hu
    simp only [keyRight,xor_bit,and_bit,off _ hu]
    rcases binary d u with p|p <;> simp [p] at a ⊢ <;> have := binary k u <;> omega
  · apply ext (rightIndex_lt (second_lt hk hy d) d) hy
    intro u hu
    have a := right_bits sub hu
    rw [rightIndex,and_bit]
    rcases binary d u with p|p <;> simp [p] at a ⊢ <;> omega

theorem avoid (sub : Sub n x (vacant n d k)) (t : Sub n y (mobile n d k)) :
    Apart n (other n d k x) (second n d k y) := by
  intro u hu
  have a := left_bits sub hu
  have b := right_bits t hu
  rcases binary d u with p|p <;> simp [p] at a b <;> omega

theorem move (hk : k < 2^n) (hx : x < 2^n) (hy : y < 2^n)
    (sub : Sub n x (vacant n d k)) (t : Sub n y (mobile n d k)) :
    let o := other n d k x
    let j := second n d k y
    first d k x = remainder n o j ^^^ change n d j := by
  dsimp only
  apply ext (first_lt hk hx d) (Nat.xor_lt_two_pow
    (remainder_lt (other_lt hk hx d) (second_lt hk hy d)) (change_lt (second_lt hk hy d) d))
  intro u hu
  have a := left_bits sub hu
  have b := right_bits t hu
  simp only [remainder,change,xor_bit,and_bit,off _ hu]
  rcases binary d u with p|p <;> simp [p] at a b ⊢ <;> omega

end MSSC.Edition2.Masks.Join
