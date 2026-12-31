import MSSC.Rows

/-!
Boolean masks for the suffix union product. Restricting the input
layers to weights u and v and the output to weight u+v eliminates
all overlapping pairs.
-/
namespace MSSC.Suffix
open Mask

deriving instance DecidableEq for MSSC.Mask.Addr

theorem cons_eq_iff {n : Nat} (x y : Bool) (a b : Addr n) :
    Addr.cons x a = Addr.cons y b ↔ x = y ∧ a = b := by
  rw [Addr.cons.injEq]

theorem decide_cons_eq {n : Nat} (x y : Bool) (a b : Addr n) :
    decide (Addr.cons x a = Addr.cons y b) = (decide (x = y) && decide (a = b)) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem beq_cons {n : Nat} (x y : Bool) (a b : Addr n) :
    (Addr.cons x a == Addr.cons y b) = ((x == y) && (a == b)) := by
  apply Bool.eq_iff_iff.mpr
  simp

def subset : {n : Nat} → Addr n → Addr n → Bool
  | _, .nil, .nil => true
  | _, .cons x a, .cons y b => (!x || y) && subset a b

def union : {n : Nat} → Addr n → Addr n → Addr n
  | _, .nil, .nil => .nil
  | _, .cons x a, .cons y b => .cons (x || y) (union a b)

def weight : {n : Nat} → Addr n → Nat
  | _, .nil => 0
  | _, .cons x a => weight a + x.toNat

def disjoint : {n : Nat} → Addr n → Addr n → Bool
  | _, .nil, .nil => true
  | _, .cons x a, .cons y b => !(x && y) && disjoint a b

theorem subset_cons {n : Nat} (x y : Bool) (a b : Addr n) :
    subset (.cons x a) (.cons y b) = true ↔ (x = true → y = true) ∧ subset a b = true := by
  cases x <;> cases y <;> simp [subset]

theorem subset_union {n : Nat} (a b s : Addr n) :
    subset (union a b) s = (subset a s && subset b s) := by
  induction a with
  | nil => cases b; cases s; rfl
  | cons x a ih =>
    cases b with
    | cons y b =>
      cases s with
      | cons z s =>
        cases x <;> cases y <;> cases z <;> simp [union, subset, ih]

theorem weight_union_le {n : Nat} (a b : Addr n) :
    weight (union a b) ≤ weight a + weight b := by
  induction a with
  | nil => cases b; exact Nat.le_refl _
  | cons x a ih =>
    cases b with
    | cons y b =>
      specialize ih b
      cases x <;> cases y <;> simp [union, weight] <;> omega

theorem disjoint_iff {n : Nat} (a b : Addr n) :
    disjoint a b = true ↔ weight (union a b) = weight a + weight b := by
  induction a with
  | nil => cases b; decide
  | cons x a ih =>
    cases b with
    | cons y b =>
      have le := weight_union_le a b
      cases x <;> cases y <;> simp [disjoint, union, weight, ih] <;> omega

theorem restricted_pair {n u v : Nat} (a b s : Addr n) (ha : weight a = u)
    (hb : weight b = v) (hs : weight s = u+v) (hu : union a b = s) :
    disjoint a b = true := by
  rw [disjoint_iff, hu, hs, ha, hb]

end MSSC.Suffix
