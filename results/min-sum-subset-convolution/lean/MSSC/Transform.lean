import MSSC.Rows

/-!
Binary arrays for the ordinary suffix. Each forward or inverse step
computes each child once, then combines their corresponding entries.
The cost here counts scalar arithmetic operations on the arrays.
-/
namespace MSSC.Suffix
open Mask

inductive Cube : Nat → Type where
  | leaf (x : Int) : Cube 0
  | fork {n : Nat} (low high : Cube n) : Cube (n+1)

namespace Cube
variable {n : Nat}

def atMask : {n : Nat} → Cube n → Addr n → Int
  | 0, .leaf x, .nil => x
  | _+1, .fork l _, .cons false a => l.atMask a
  | _+1, .fork _ h, .cons true a => h.atMask a

def init : (n : Nat) → (Addr n → Int) → Cube n
  | 0, f => .leaf (f .nil)
  | k+1, f => .fork (init k (fun a => f (.cons false a))) (init k (fun a => f (.cons true a)))

theorem atMask_init (n : Nat) (f : Addr n → Int) (a : Addr n) :
    (init n f).atMask a = f a := by
  induction n with
  | zero => cases a; rfl
  | succ n ih =>
    cases a with
    | cons x t => cases x <;> exact ih _ t

theorem ext {x y : Cube n} (h : ∀ a, x.atMask a = y.atMask a) : x = y := by
  induction x with
  | leaf x =>
    cases y with
    | leaf y => exact congrArg leaf (h .nil)
  | fork x₀ x₁ i₀ i₁ =>
    cases y with
    | fork y₀ y₁ =>
      rw [i₀ (y:=y₀) (fun a => h (.cons false a)),i₁ (y:=y₁) (fun a => h (.cons true a))]

def zip (op : Int → Int → Int) : {n : Nat} → Cube n → Cube n → Cube n
  | 0, .leaf x, .leaf y => .leaf (op x y)
  | _+1, .fork l h, .fork a b => .fork (zip op l a) (zip op h b)

theorem atMask_zip (op : Int → Int → Int) (x y : Cube n) (s : Addr n) :
    (zip op x y).atMask s = op (x.atMask s) (y.atMask s) := by
  induction x with
  | leaf => cases y; cases s; rfl
  | fork l h il ih =>
    cases y
    cases s with
    | cons b s => cases b
                  · exact il _ _
                  · exact ih _ _

def transform (op : Int → Int → Int) : {n : Nat} → Cube n → Cube n
  | 0, x => x
  | _+1, .fork l h =>
    let lo := transform op l
    let hi := transform op h
    .fork lo (zip op hi lo)

def zeta (x : Cube n) := transform (· + ·) x
def mobius (x : Cube n) := transform (· - ·) x

theorem mobius_zeta (x : Cube n) : x.zeta.mobius = x := by
  induction x with
  | leaf => rfl
  | fork l h il ih =>
    change fork (mobius (zeta l))
      (zip (· - ·) (mobius (zip (· + ·) (zeta h) (zeta l))) (mobius (zeta l))) = _
    have linear {m : Nat} (u v : Cube m) :
        mobius (zip (· + ·) u v) = zip (· + ·) (mobius u) (mobius v) := by
      induction u with
      | leaf => cases v; rfl
      | fork a b ia ib =>
        cases v with
        | fork c d =>
          unfold mobius at *
          rw [zip,transform,ia,ib,transform,transform,zip]
          apply ext
          intro s
          cases s with
          | cons e s => cases e <;> simp only [atMask,atMask_zip] <;> omega
    rw [linear,il,ih]
    congr 1
    apply ext
    intro s
    simp only [atMask_zip]
    omega

end Cube
end MSSC.Suffix
