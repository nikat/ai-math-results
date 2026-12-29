import Std

/-!
# Summing the final relator identities

All coefficients are integral. We use twice the period, so no separate
argument for odd periods is needed. The correction in the sum over
even positions in fact cancels pointwise with its reflected equation.
-/
namespace ClockSpectra.KModule
open Lean.Grind
variable {M : Type} [IntModule M]

structure Powers (M : Type) [IntModule M] where
  act : Int → M → M
  zero : ∀ x, act 0 x=x
  cat : ∀ i j x, act i (act j x)=act (i+j) x
  add : ∀ i x y, act i (x+y)=act i x+act i y

theorem Powers.nil (L : Powers M) (i : Int) : L.act i 0=0 := by
  have h := L.add i 0 0
  rw [AddCommMonoid.add_zero] at h
  grind

theorem Powers.sub (L : Powers M) (i : Int) (x y : M) :
    L.act i (x-y)=L.act i x-L.act i y := by
  have h := L.add i (x-y) y
  rw [show x-y+y=x by grind] at h
  grind

def sum (a : Int → M) : Nat → M
  | 0 => 0
  | n+1 => sum a n+a n

def diff (C : Int → M) (u : Int) := C u-C (u+1)
def twice (x : M) := x+x

theorem sum_pair (q : Int → M) (n : Nat) :
    sum q (2*(n+1))=sum q (2*n)+q (2*n)+q (2*n+1) := by
  rw [Nat.mul_succ,sum,sum]
  simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int]

/-- The two quantities q and x are twice the first Q contribution and
the successive differences of C. -/
structure Reflected (L : Powers M) (q C : Int → M) (z : M) : Prop where
  fixed : ∀ i, L.act i z=z
  value : ∀ i, q i = -(twice z)+L.act (2*i-1) (diff C (-i))
  equation : ∀ u, u%2=0 → q (u+1)+L.act 2 (q u) +
    (twice (twice z)+diff C u+L.act 2 (diff C (u-1)))=0

variable {L : Powers M} {q C : Int → M} {z : M}

theorem Reflected.raw (h : Reflected L q C z) (u : Int) (hu : u%2=0) :
    diff C u + L.act 2 (diff C (u-1)) +
      L.act (2*u+1) (diff C (-u)+diff C (-u-1)) = 0 := by
  have he := h.equation u hu
  rw [h.value,h.value,show -(u+1)= -u-1 by omega,show 2*(u+1)-1=2*u+1 by omega,
    show -(twice z)+L.act (2*u-1) (diff C (-u)) =
      L.act (2*u-1) (diff C (-u))-twice z by grind,
    L.sub,L.cat,show 2+(2*u-1)=2*u+1 by omega] at he
  unfold twice at he
  rw [L.add 2 z z,h.fixed] at he
  rw [L.add]
  grind

theorem Reflected.cancel (h : Reflected L q C z) (u : Int) (hu : u%2=0) :
    q (u+1)+q u + twice (twice z)+diff C u+diff C (u-1)=0 := by
  have hf := congrArg (L.act (2*u-1)) (h.raw (-u) (by omega))
  rw [Int.neg_neg,L.add,L.add,L.cat,L.cat,L.nil,show 2*u-1+2=2*u+1 by omega,
    show 2*u-1+(2*(-u)+1)=0 by omega,L.zero] at hf
  rw [h.value,h.value,show -(u+1)= -u-1 by omega,show 2*(u+1)-1=2*u+1 by omega]
  unfold twice
  grind


theorem Reflected.telescope (h : Reflected L q C z) (n : Nat) :
    sum q (2*n)+(4*(n:Int)) • z + C (-1)-C (2*(n:Int)-1) = 0 := by
  induction n with
  | zero =>
    rw [sum,Int.natCast_zero,Int.mul_zero,Int.mul_zero,IntModule.zero_zsmul]
    grind
  | succ n ih =>
    have hx := h.cancel (2*(n:Int)) (by omega)
    unfold diff twice at hx
    rw [sum_pair,Int.natCast_add_one,show 4*((n:Int)+1)=4*n+4 by omega,
      show 2*((n:Int)+1)-1=2*n+1 by omega,IntModule.add_zsmul]
    grind

theorem Reflected.torsion (h : Reflected L q C z) {n : Nat}
    (period : ∀ i, C (i+n) = C i)
    (balance : sum q (2*n) = (4*(n:Int)) • z) : (8*(n:Int)) • z=0 := by
  have he := h.telescope n
  rw [balance,show 2*(n:Int)-1=(-1+n)+n by omega,period,period] at he
  rw [show 8*(n:Int)=4*n+4*n by omega,IntModule.add_zsmul]
  grind

end ClockSpectra.KModule
