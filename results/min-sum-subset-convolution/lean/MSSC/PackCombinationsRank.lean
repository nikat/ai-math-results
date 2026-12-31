import MSSC.PackCombinationsWays

/-! Enumerate masks of a given weight in increasing integer order.
At each set position j we skip all words having that same high
prefix, a zero at j and the remaining ones below j. -/
namespace MSSC.Edition2.Combinations
open Covering.Quota

def rank (d _a x : Nat) := nsum (fun j => x/2^j%2 * ways j (ones (j+1) x)) d

def unrank : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | d+1,a,i =>
    if i < ways d a then unrank d a i
    else unrank d (a-1) (i-ways d a) + 2^d

theorem bits_mod {i d : Nat} (x : Nat) (lt : i < d) :
    (x%2^d)/2^i%2 = x/2^i%2 := by
  have eq (z : Nat) : z/2^i%2 = (z%2^(i+1))/2^i := by
    rw [Nat.pow_succ,Nat.mod_mul_right_div_self]
  rw [eq,eq x,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ lt)]

theorem ones_mod {i d : Nat} (x : Nat) (le : i ≤ d) : ones i (x%2^d) = ones i x :=
  nsum_congr fun _ h => bits_mod _ (Nat.lt_of_lt_of_le h le)

theorem rank_mod (d a x : Nat) : rank d a (x%2^d) = rank d a x := by
  apply nsum_congr
  intro j hj
  rw [bits_mod _ hj,ones_mod x hj]

theorem split (d x : Nat) (hx : x < 2^(d+1)) :
    x < 2^d ∧ x/2^d%2 = 0 ∨
    2^d ≤ x ∧ x/2^d%2 = 1 ∧ x = x%2^d+2^d := by
  rw [Nat.pow_succ] at hx
  have z := Nat.div_add_mod x (2^d)
  by_cases low : x < 2^d
  · left
    simp [low,Nat.div_eq_of_lt low]
  have lt : x / 2^d < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    (by omega)
  have hi : 1 ≤ x / 2^d := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
  have eq : x/2^d = 1 := by omega
  rw [eq,Nat.mul_one] at z
  right
  omega

theorem rank_lt {x d a : Nat} (hx : x < 2^d) (hw : ones d x = a) :
    rank d a x < ways d a := by
  induction d generalizing x a with
  | zero =>
    subst a
    exact Nat.zero_lt_one
  | succ d ih =>
    rw [show ones (d+1) x = ones d x + x/2^d%2 from rfl] at hw
    have cur : rank d (ones d x) x < ways d (ones d x) := by
      rw [← rank_mod d _ x]
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos _)) (ones_mod _ (Nat.le_refl _))
    change rank d (ones d x) x + x/2^d%2 * ways d (ones (d+1) x) < ways (d+1) a
    rcases split d x hx with ⟨_,z⟩|⟨_,o,_⟩
    · rw [z,Nat.add_zero] at hw
      rw [z,Nat.zero_mul,Nat.add_zero,← hw]
      cases h : ones d x with
      | zero => rw [h,ways_nil] at cur; rwa [ways_nil]
      | succ q => rw [h] at cur; rw [ways_succ]; omega
    · rw [o] at hw
      rw [o,Nat.one_mul,show ones (d+1) x = ones d x+1 by
        change ones d x+x/2^d%2 = _; rw [o],← hw,ways_succ]
      omega

end MSSC.Edition2.Combinations
