import MSSC.PackOuterMasks

/-! Majorize pair counts by a product of positive local weights.
A site is indexed by a mask bit and two membership bits. -/
namespace MSSC.Edition2.Binary.Site
open Mask

abbrev Local (α : Type) := Bool → Bool → Bool → α

def prod (f : Local Nat) : {n : Nat} → Addr n → Addr n → Addr n → Nat
  | 0,.nil,.nil,.nil => 1
  | _+1,.cons d D,.cons x X,.cons y Y => f d x y * prod f D X Y

def hits (p : Local Bool) : {n : Nat} → Addr n → Addr n → Addr n → Nat
  | 0,.nil,.nil,.nil => 0
  | _+1,.cons d D,.cons x X,.cons y Y => (p d x y).toNat + hits p D X Y

def check (p : Local Bool) (d x y : Bool) := (p d x y).toNat

def mark (p : Local Bool) (v : Nat) (d x y : Bool) := v ^ (p d x y).toNat

def times (a b : Local Nat) (d x y : Bool) := a d x y * b d x y

def factor (f : Local Nat) (b : Bool) :=
  (f b false false+f b false true)+(f b true false+f b true true)

def pairs {n : Nat} (test : Addr n → Addr n → Bool) :=
  addressSum n fun X => addressSum n fun Y => if test X Y then (1 : Int) else 0

variable {n : Nat}

theorem prod_mark (p : Local Bool) (v : Nat) (D X Y : Addr n) :
    prod (mark p v) D X Y = v ^ hits p D X Y := by
  induction D with
  | nil => cases X; cases Y; rfl
  | cons d D ih =>
    cases X; cases Y
    rw [prod,hits,mark,Nat.pow_add,ih]

theorem prod_times (a b : Local Nat) (D X Y : Addr n) :
    prod (times a b) D X Y = prod a D X Y * prod b D X Y := by
  induction D with
  | nil => cases X; cases Y; rfl
  | cons d D ih =>
    cases X; cases Y
    simp only [prod,times,ih]
    ac_rfl

theorem prod_all (f : Local Nat) (D : Addr n) :
    addressSum n (fun X => addressSum n fun Y => (↑(prod f D X Y) : Int)) =
      Weights.score ⟨factor f false,factor f true⟩ D := by
  induction D with
  | nil => rfl
  | @cons n d D ih =>
    rw [addressSum]
    simp only [addressSum,prod,Int.natCast_mul,Suffix.sum_left,Suffix.sum_add,ih]
    rw [Weights.cons]
    cases d <;> simp only [factor,Bool.false_eq_true,↓reduceIte,Int.natCast_add,Int.add_mul]

theorem sum_mono (f g : Addr n → Int) (le : ∀ x, f x ≤ g x) :
    addressSum n f ≤ addressSum n g := by
  induction n with
  | zero => exact le _
  | succ n ih =>
    rw [addressSum,addressSum]
    exact Int.add_le_add (ih _ _ fun _ => le _) (ih _ _ fun _ => le _)

theorem count_le (f : Local Nat) (D : Addr n) (test : Addr n → Addr n → Bool) (v : Nat)
    (eq : ∀ X Y, test X Y = true → prod f D X Y = v) :
    pairs test * ↑v ≤ Weights.score ⟨factor f false,factor f true⟩ D := by
  rw [← prod_all,pairs,← Suffix.sum_right]
  apply sum_mono
  intro X
  rw [← Suffix.sum_right]
  apply sum_mono
  intro Y
  split
  next h => rw [eq X Y h,Int.one_mul]; exact Int.le_refl _
  next => rw [Int.zero_mul]; exact Int.natCast_nonneg _

end MSSC.Edition2.Binary.Site
