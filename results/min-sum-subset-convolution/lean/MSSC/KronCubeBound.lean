import MSSC.KronCount

/-!
Magnitude bounds for addition and subtraction transforms. Every recursive
call on an r-dimensional subcube gains at most r bits. The bound includes
both children before the zip, so it does not require cancellation.
-/
namespace MSSC.Kron
open Suffix Mask

variable {p m n : Nat}

def ColumnBound (w : Nat) (xs : Columns (Fin p) m n) : Prop :=
  ∀ x ∈ xs, ∀ i, (x.2.atMask i).natAbs ≤ 2^w

theorem transform_bound (op : Int → Int → Int)
    (hop : ∀ a b, (op a b).natAbs ≤ a.natAbs + b.natAbs)
    (x : Cube n) {w : Nat} (h : ∀ i, (x.atMask i).natAbs ≤ 2^w) (j : Addr n) :
    ((x.transform op).atMask j).natAbs ≤ 2^(n+w) := by
  induction x with
  | leaf x => rw [Nat.zero_add]; exact h j
  | @fork n l r il ir =>
    have lo := il (fun i => h (.cons false i))
    have hi := ir (fun i => h (.cons true i))
    rw [Nat.succ_add,Nat.pow_succ,Nat.mul_two]
    cases j with
    | cons b i =>
      cases b with
      | false => exact Nat.le_trans (lo i) (Nat.le_add_right _ _)
      | true =>
        simp only [Cube.transform,Cube.atMask,Cube.atMask_zip]
        exact Nat.le_trans (hop _ _) (Nat.add_le_add (hi i) (lo i))

/-- Inputs to the recursive calls of the transform, including the root. -/
inductive Subcube : {r n : Nat} → Cube r → Cube n → Prop where
  | root {n : Nat} (x : Cube n) : Subcube x x
  | low {r n : Nat} {x : Cube r} {l h : Cube n} :
      Subcube x l → Subcube x (.fork l h)
  | high {r n : Nat} {x : Cube r} {l h : Cube n} :
      Subcube x h → Subcube x (.fork l h)

theorem transform_intermediate_bound (op : Int → Int → Int)
    (hop : ∀ a b, (op a b).natAbs ≤ a.natAbs + b.natAbs)
    {x : Cube n} {w : Nat} (h : ∀ i, (x.atMask i).natAbs ≤ 2^w)
    {r : Nat} {y : Cube r} (sub : Subcube y x) (j : Addr r) :
    ((Cube.transformCounted op y).1.atMask j).natAbs ≤ 2^(r+w) := by
  rw [Cube.transformCounted_value]
  apply transform_bound op hop
  induction sub with
  | root => exact h
  | low _ ih => exact ih (fun i => h (.cons false i))
  | high _ ih => exact ih (fun i => h (.cons true i))

theorem forward_bound (u : Nat) {xs : Columns (Fin p) m n} {w : Nat}
    (h : ColumnBound w xs) : ColumnBound (n+w) (forward u xs) := by
  intro y hy j
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  apply transform_bound (· + ·) Int.natAbs_add_le
  intro i
  rw [Cube.atMask_init,layer]
  split
  · exact h x hx i
  · exact Nat.zero_le _

theorem inverse_bound (f : Addr n → Int) {w : Nat}
    (h : ∀ i, (f i).natAbs ≤ 2^w) (j : Addr n) :
    ((inverseCounted f).1.atMask j).natAbs ≤ 2^(n+w) := by
  rw [inverseCounted_value]
  apply transform_bound (· - ·) Int.natAbs_sub_le
  intro i
  rw [Cube.atMask_init]
  exact h i

end MSSC.Kron
