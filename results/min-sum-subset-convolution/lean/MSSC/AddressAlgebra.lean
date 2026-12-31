import MSSC.Rows

/-! Finite integer sums over binary addresses, including length zero. -/
namespace MSSC.Suffix
open Mask

theorem sum_add (n : Nat) (f g : Addr n → Int) :
    addressSum n (fun a => f a + g a) = addressSum n f + addressSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [addressSum,ih]
    omega

theorem sum_sub (n : Nat) (f g : Addr n → Int) :
    addressSum n (fun a => f a - g a) = addressSum n f - addressSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [addressSum,ih]
    omega

theorem sum_zero (n : Nat) : addressSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [addressSum,ih,Int.add_zero]

theorem sum_swap (m n : Nat) (f : Addr m → Addr n → Int) :
    addressSum m (fun a => addressSum n (f a)) =
      addressSum n (fun b => addressSum m (fun a => f a b)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [addressSum, sum_add]
    rw [ih (fun a => f (.cons false a)),ih (fun a => f (.cons true a))]

theorem sum_left (n : Nat) (c : Int) (f : Addr n → Int) :
    addressSum n (fun a => c * f a) = c * addressSum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [addressSum,ih,Int.mul_add]

theorem sum_right (n : Nat) (c : Int) (f : Addr n → Int) :
    addressSum n (fun a => f a * c) = addressSum n f * c := by
  simp only [Int.mul_comm _ c, sum_left]

theorem sum_mul (m n : Nat) (f : Addr m → Int) (g : Addr n → Int) :
    addressSum m f * addressSum n g =
      addressSum m (fun a => addressSum n (fun b => f a * g b)) := by
  simp only [sum_left,sum_right]

/-- A sum supported on one address needs no equality decision. -/
private theorem sum_supported {n : Nat} (s : Addr n) (f : Addr n → Int)
    (off : ∀ a, a ≠ s → f a = 0) : addressSum n f = f s := by
  induction s with
  | nil => rfl
  | @cons n bit tail ih =>
    cases bit
    · have zero : (fun a => f (.cons true a)) = (fun _ => 0) := by
        funext a
        exact off _ (by intro h; cases h)
      rw [addressSum,zero,sum_zero,Int.add_zero]
      exact ih _ (fun a ne => off _ (by intro h; cases h; exact ne rfl))
    · have zero : (fun a => f (.cons false a)) = (fun _ => 0) := by
        funext a
        exact off _ (by intro h; cases h)
      rw [addressSum,zero,sum_zero,Int.zero_add]
      exact ih _ (fun a ne => off _ (by intro h; cases h; exact ne rfl))

theorem sum_ite {n : Nat} [DecidableEq (Addr n)] (s : Addr n) (f : Addr n → Int) :
    addressSum n (fun a => if a = s then f a else 0) = f s := by
  rw [sum_supported s _ (fun a ne => ite_eq_right ne), ite_eq_left rfl]

end MSSC.Suffix
