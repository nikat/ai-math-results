import MSSC.PackCyclicCall
import MSSC.PackCyclicPlan

/-! On ordinary suffixes the two alternate output roles use the
identity U ⊔ V = S iff V ⊔ Sᶜ = Uᶜ. Negate the group key at every
input-output exchange. -/
namespace MSSC.Edition2.Suffix
open Kron

def flip (d x : Nat) := x ^^^ (2^d-1)

variable {d x y z a b c m : Nat}

theorem flip_lt (h : x < 2^d) : flip d x < 2^d :=
  Nat.xor_lt_two_pow h (by have := Nat.two_pow_pos d;omega)

theorem flip_bit (x : Nat) {j : Nat} (h : j < d) : cell (flip d x) j + cell x j = 1 := by
  have eq := Nat.testBit_xor x (2^d-1) j
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true h] at eq
  change Nat.testBit (flip d x) j = _ at eq
  simp only [Nat.testBit_eq_decide_div_mod_eq] at eq
  unfold cell
  by_cases t : x/2^j%2 = 1 <;> simp [t] at eq <;> omega

theorem flip_ones (x d : Nat) : ones d (flip d x) + ones d x = d := by
  suffices h : ∀ k ≤ d, ones k (flip d x) + ones k x = k from h d (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro h
    have p := ih (by omega)
    have q := flip_bit x h
    rw [ones_succ,ones_succ]
    omega

theorem rotate : Union d y (flip d z) (flip d x) ↔ Union d x y z := by
  constructor <;> intro h j hj <;>
    have a := flip_bit z hj <;> have b := flip_bit x hj <;> have e := h j hj <;> omega

def dual (d : Nat) (x : Record a m) : Record a m := (x.1,flip d x.2.1,-x.2.2.1,x.2.2.2)

theorem dual_twice (d : Nat) (x : Record a m) : dual d (dual d x) = x := by
  simp [dual,flip,Nat.xor_assoc]

theorem layer_dual {xs : List (Record a m)} {A : Nat} (h : Layer xs d A) :
    Layer (xs.map (dual d)) d (d-A) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have t := flip_ones x.2.1 d
  rw [(h x hx).2] at t
  exact ⟨flip_lt (h x hx).1,by rw [dual];simp only;omega⟩

variable (Q : Nat) (T : Tensor3 a b c) (d : Nat)

def entry (x : Record a m) (y : Record b m) (z : Record c m) :=
  if ExactFilter.hit Q (x.2.2.1+y.2.2.1-z.2.2.1) ∧ Union d x.2.1 y.2.1 z.2.1 then
    z.2.2.2*(x.2.2.2*y.2.2.2*Tensor.product m (fun i => T (x.1 i) (y.1 i) (z.1 i)))
  else 0

theorem turn (x : Record a m) (y : Record b m) (z : Record c m) :
    entry Q (fun j k i => T i j k) d y (dual d z) (dual d x) = entry Q T d x y z := by
  simp only [entry,dual,rotate,show y.2.2.1 + -z.2.2.1 - -x.2.2.1 =
    x.2.2.1+y.2.2.1-z.2.2.1 by omega]
  split <;> ac_rfl

end MSSC.Edition2.Suffix
