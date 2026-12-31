import MSSC.PackWeight

/-! A nonnegative mask score depending only on the zero and one
counts. Its total over a binary cube has a two-term product formula. -/
namespace MSSC.Edition2.Binary
open Mask

structure Weights where
  off : Nat
  on : Nat

def Weights.score (u : Weights) {m : Nat} (a : Addr m) : Int :=
  ↑(u.off^(m-weight a)*u.on^weight a : Nat)

theorem Weights.cons (u : Weights) {m : Nat} (a : Addr m) (b : Bool) :
    u.score (.cons b a) = (if b then (↑u.on : Int) else ↑u.off) * u.score a := by
  have h := weight_le a
  unfold score
  rw [weight_cons]
  cases b with
  | false =>
    simp only [Bool.toNat_false,Nat.add_zero,Bool.false_eq_true,↓reduceIte]
    rw [show m+1-weight a = m-weight a+1 by omega,Nat.pow_succ',Nat.mul_assoc,Int.natCast_mul]
  | true =>
    simp only [Bool.toNat_true,Nat.add_sub_add_right,↓reduceIte]
    rw [Nat.pow_succ',Nat.mul_left_comm,Int.natCast_mul]

theorem Weights.total (u : Weights) (m : Nat) :
    addressSum m u.score = (↑u.off+↑u.on)^m := by
  induction m with
  | zero =>
    change (↑(u.off^0*u.on^0) : Int) = _
    simp
  | succ m ih =>
    rw [addressSum]
    simp only [u.cons, Bool.false_eq_true, ↓reduceIte,Suffix.sum_left,ih]
    rw [← Int.add_mul,Int.pow_succ']

theorem Weights.pos (u : Weights) (m : Nat) (nonzero : 0 < u.off+u.on) :
    0 < addressSum m u.score := by rw [u.total]; exact Int.pow_pos (by omega)

theorem Weights.nonneg (u : Weights) {m : Nat} (a : Addr m) : 0 ≤ u.score a :=
  Int.natCast_nonneg _

variable {I : Type} {S : Scope I} {w a b : I → Nat}

theorem compile_weights (width : Reads S w) (W : Poly S.n w)
    (off : Reads S a) (on : Reads S b) :
    Feed S w (fun x m => Weights.score ⟨a x,b x⟩ m) := by
  intro J D p ctx i idx inside
  have size := W.view ctx
  have bit := width.view ctx
  have pop := idx.ones bit size
  have few (y : J) : ones (w (p y)) (i y) ≤ w (p y) := by
    have := weight_le (unravel (w (p y)) (i y))
    rwa [weight,offset_unravel (inside y)] at this
  have non : Poly D.n (fun y => w (p y)-ones (w (p y)) (i y)) :=
    size.le fun _ => Nat.sub_le ..
  have yes := size.le few
  have one := (off.view ctx).power (bit.sub pop) non
  have two := (on.view ctx).power pop yes
  apply Read.congr (one.mul two)
  intro y
  simp only [Weights.score,weight,offset_unravel (inside y)]

end MSSC.Edition2.Binary
