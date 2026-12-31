import MSSC.PackMaskPlaces

/-! Coordinate insertion preserves the local Hamming layer.
Complementing the larger mask characterizes disjointness. -/
namespace MSSC.Edition2.Masks
open MSSC.Edition2.Suffix

variable {n s x y z : Nat}

theorem scatter_sum (n s x : Nat) :
    nsum (fun i => cell s i * cell x (ones i s)) n = ones (ones n s) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nsum,ih,ones_succ s]
    rcases binary s n with h|h
    · simp only [h,Nat.zero_mul,Nat.add_zero]
    · rw [h,Nat.one_mul,ones_succ]

theorem scatter_count (n s x : Nat) : ones n (scatter n s x) = ones (ones n s) x :=
  (nsum_congr (fun _ h => scatter_bit s x h)).trans (scatter_sum ..)

theorem scatter_sub (n s x : Nat) : Sub n (scatter n s x) s := by
  intro i hi
  rw [scatter_bit _ _ hi]
  rcases binary x (ones i s) with h|h <;> simp [h]

theorem Sub.deposit (p : Sub n x s) (h : x < 2^n) :
    scatter n s (gather n s x) = x := by
  rw [scatter_gather n _ _ h,Nat.and_comm,(sub_iff h).mp p]

theorem Sub.gather_count (p : Sub n x s) (h : x < 2^n) :
    ones (ones n s) (gather n s x) = ones n x := by
  rw [← scatter_count,p.deposit h]

theorem Sub.difference (p : Sub n x s) : Union n x (s ^^^ x) s := by
  intro i hi
  rw [xor_bit]
  have := p i hi
  have := binary s i
  omega

theorem apart_flip : Apart n x y ↔ Sub n x (flip n y) := by
  constructor <;> intro a i hi <;> have := a i hi <;> have := flip_bit y hi <;> omega

theorem Apart.sum (p : Apart n x y) : Union n x y (x ^^^ y) := by
  intro i hi
  rw [xor_bit,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (p i hi))]

theorem union_count (p : Union n x y z) : ones n x + ones n y = ones n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih fun i hi => p i (by omega)
    have := p n (by omega)
    rw [ones_succ,ones_succ,ones_succ]
    omega

theorem union_sum (p : Union n x y z) (a : x < 2^n) (b : y < 2^n) (c : z < 2^n) :
    x+y = z := by
  simpa only [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c] using of_union x y p

theorem union_xor (p : Union n x y z) (a : x < 2^n) (b : y < 2^n) (c : z < 2^n) :
    x ^^^ y = z := by
  apply ext (Nat.xor_lt_two_pow a b) c
  intro i hi
  rw [xor_bit,p i hi,Nat.mod_eq_of_lt (by have := binary z i;omega)]

theorem gather_xor (n s x y : Nat) :
    gather n s (x ^^^ y) = gather n s x ^^^ gather n s y := by
  apply ext (gather_lt ..) (Nat.xor_lt_two_pow (gather_lt ..) (gather_lt ..))
  intro i hi
  obtain ⟨j,hj,e,rfl⟩ := place hi
  rw [xor_bit,gather_bit _ hj e,gather_bit _ hj e,gather_bit _ hj e,xor_bit]

theorem scatter_xor (n s x y : Nat) :
    scatter n s (x ^^^ y) = scatter n s x ^^^ scatter n s y := by
  apply ext (scatter_lt ..) (Nat.xor_lt_two_pow (scatter_lt ..) (scatter_lt ..))
  intro i hi
  rw [xor_bit,scatter_bit _ _ hi,scatter_bit _ _ hi,scatter_bit _ _ hi,xor_bit]
  rcases binary s i with h|h <;> simp [h]

end MSSC.Edition2.Masks
