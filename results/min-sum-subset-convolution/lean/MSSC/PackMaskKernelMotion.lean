import MSSC.PackOccurrence

/-! Motion of the physical input mask under an address change.
The ordinary suffix, frozen region and back of each letter stay
fixed. The motion depends on the cell and is independent of its cut. -/
namespace MSSC.Edition2.Dense.Pattern
open Block Masks MSSC.Edition2.Suffix

variable {m d r n : Nat} {p : Sheet m d r}

namespace Motion

theorem packed_xor {x y : Nat} (hx : x < 2^m) (hy : y < 2^m) (u v : Nat) :
    (x+2^m*u) ^^^ (y+2^m*v) = (x ^^^ y) + 2^m*(u ^^^ v) := by
  have h := Nat.mod_add_div ((x+2^m*u) ^^^ (y+2^m*v)) (2^m)
  rw [Nat.xor_mod_two_pow,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.xor_div_two_pow,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.zero_add,Nat.zero_add] at h
  exact h.symm

theorem binary_xor {x y z : Kron.Word (2^m) n}
    (h : ∀ i, (z i).val = (x i).val ^^^ (y i).val) :
    Little.binary m z = Little.binary m x ^^^ Little.binary m y := by
  have cap := Nat.xor_lt_two_pow (Little.small m x) (Little.small m y)
  rw [← Little.binary_field m cap]
  congr 1
  funext i
  apply Fin.ext
  rw [Little.field_xor,Little.field_binary,Little.field_binary]
  exact h i

/-- Any one split exposes the action on all low bits. No global
nonemptiness assumption on the family of splits is required. -/
theorem shift_add (p : Sheet m d r) (i : Fin r) (a b : Mask.Addr p.L.t) :
    p.shift (Mask.translate a b) = p.shift a ^^^ p.shift b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases lt : k < m+d
  · let j : Fin (m+d) := ⟨(p.order i).get k,(p.order i).bound lt⟩
    have e : (p.order i).pos j.val = k := (p.order i).pos_get lt
    have h := p.lin i a b j
    dsimp only at h
    rw [p.action,p.action,p.action,e] at h
    rw [Nat.testBit_xor]
    change bit _ k = (bit (p.shift a) k ^^ bit (p.shift b) k)
    refine h.trans ?_
    cases bit (p.shift a) k <;> cases bit (p.shift b) k <;> rfl
  · have small (u : Mask.Addr p.L.t) : p.shift u < 2^k :=
      Nat.lt_of_lt_of_le (p.bound u) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow (small _),
      Nat.testBit_lt_two_pow (Nat.xor_lt_two_pow (small a) (small b))]

theorem shift_zero (p : Sheet m d r) (i : Fin r) :
    p.shift (Mask.zeroAddr _) = 0 := by
  have h := shift_add p i (Mask.zeroAddr _) (Mask.zeroAddr _)
  rwa [Mask.zero_translate,Nat.xor_self] at h

def delta (p : Sheet m d r) (c : Fin p.cells) (a : Mask.Addr p.L.t) :=
  Join.change m (p.shift a) (p.cell c).J

def letter (p : Sheet m d r) (c : Fin p.cells) (a : Mask.Addr p.L.t) :=
  put (p.order (p.split c)) (delta p c a) 0

def letters (p : Sheet m d r) (c : p.Tests n) (a : Nat) :=
  Little.binary (m+d) fun i => letter p (c i) (Little.addr p.L.t a i)

theorem letter_add (p : Sheet m d r) (c : Fin p.cells) (a b : Mask.Addr p.L.t) :
    (letter p c (Mask.translate a b)).val = (letter p c a).val ^^^ (letter p c b).val := by
  simp only [letter,put,Nat.mul_zero,Nat.add_zero,delta,Join.change,shift_add p (p.split c),
    Nat.and_xor_distrib_right]
  exact (p.order (p.split c)).push_linear ..

theorem letters_linear (p : Sheet m d r) (c : p.Tests n) : Linear (letters p c) := by
  intro x y
  apply binary_xor
  intro i
  rw [Little.addr_xor]
  exact letter_add ..

theorem atMask_xor (v : Pattern p) {x y u f : Nat} (hx : x < 2^v.z.n)
    (hy : y < 2^v.z.n) (hu : u < 2^v.D) (hf : f < 2^v.f) (a b : Nat) :
    v.atMask x u f a ^^^ v.atMask y 0 0 b = v.atMask (x ^^^ y) u f (a ^^^ b) := by
  rw [atMask,atMask,atMask,← v.perm.push_linear,combine,combine,combine,packed_xor hx hy,
    packed_xor hu (Nat.two_pow_pos _),packed_xor hf (Nat.two_pow_pos _),
    Nat.xor_zero,Nat.xor_zero]

end Motion

variable (v : Pattern p)

def maskMotion (c : v.Place) (a : Nat) :=
  v.atMask (Join.change v.z.n (v.delta a) (v.front c).J) 0 0
    (Motion.letters p (v.blocks c) (v.localCode a))

theorem maskMotion_lt (c : v.Place) (a : Nat) : v.maskMotion c a < 2^v.n :=
  v.perm.push_lt _

theorem maskMotion_linear (c : v.Place) : Linear (v.maskMotion c) := by
  intro x y
  rw [maskMotion,maskMotion,maskMotion,
    Motion.atMask_xor v (Join.change_lt (v.front c).wJ _) (Join.change_lt (v.front c).wJ _)
      (Nat.two_pow_pos _) (Nat.two_pow_pos _),
    v.delta_linear,v.local_linear,Motion.letters_linear]
  simp only [Join.change,Nat.and_xor_distrib_right]

end MSSC.Edition2.Dense.Pattern
