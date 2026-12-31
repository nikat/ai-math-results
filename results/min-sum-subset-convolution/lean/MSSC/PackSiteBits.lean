import MSSC.PackPairCount

/-! Relate the numerical mask predicates in the programs to
the local products used to choose the address columns. -/
namespace MSSC.Edition2.Masks
open Mask RAM.Flow.Butterfly Binary Binary.Site MSSC.Edition2.Suffix

def bit (x i : Nat) := x.testBit i

theorem bit_cell (x i : Nat) : (bit x i).toNat = cell x i := by
  rw [bit,Nat.testBit_eq_decide_div_mod_eq,cell]
  by_cases a : x/2^i%2 = 1 <;> simp [a] <;> omega

theorem bit_one (x i : Nat) : bit x i = true ↔ cell x i = 1 := by
  rw [bit,Nat.testBit_eq_decide_div_mod_eq,cell,decide_eq_true_eq]

variable {n d x y : Nat}
theorem checked (f : Local Bool) (D X Y : Addr n)
    (h : ∀ i < n, f (bit (offset D) i) (bit (offset X) i) (bit (offset Y) i) = true) :
    prod (check f) D X Y = 1 := by
  induction D with
  | nil => cases X;cases Y;rfl
  | @cons n d D ih =>
    cases X with | cons x X =>
    cases Y with | cons y Y =>
    have t := h n (Nat.lt_succ_self n)
    simp only [bit,high_bit] at t
    rw [prod,check,t,Bool.toNat_true,Nat.one_mul]
    apply ih
    intro i hi
    simpa only [bit,low_bit _ _ hi] using h i (Nat.lt_succ_of_lt hi)

theorem site_hits (f : Local Bool) (D X Y : Addr n) :
    hits f D X Y = nsum (fun i =>
      (f (bit (offset D) i) (bit (offset X) i) (bit (offset Y) i)).toNat) n := by
  induction D with
  | nil => cases X;cases Y;rfl
  | @cons n d D ih =>
    cases X with | cons x X =>
    cases Y with | cons y Y =>
    rw [hits,nsum,Nat.add_comm,ih]
    simp only [bit,high_bit]
    congr 1
    exact nsum_congr fun i hi => by simp only [low_bit _ _ hi]

theorem checked_num (f : Local Bool) (a : d < 2^n) (b : x < 2^n) (c : y < 2^n)
    (h : ∀ i < n, f (bit d i) (bit x i) (bit y i) = true) :
    prod (check f) (unravel n d) (unravel n x) (unravel n y) = 1 := by
  apply checked
  simpa only [offset_unravel a,offset_unravel b,offset_unravel c] using h

theorem hits_num (f : Local Bool) (a : d < 2^n) (b : x < 2^n) (c : y < 2^n) :
    hits f (unravel n d) (unravel n x) (unravel n y) =
      nsum (fun i => (f (bit d i) (bit x i) (bit y i)).toNat) n := by
  rw [site_hits,offset_unravel a,offset_unravel b,offset_unravel c]

theorem weight_num (a : x < 2^n) : weight (unravel n x) = ones n x := by
  rw [weight,offset_unravel a]

end MSSC.Edition2.Masks
