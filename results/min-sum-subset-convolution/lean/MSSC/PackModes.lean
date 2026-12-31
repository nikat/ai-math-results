import MSSC.PackWords

/-! An elementary integer bound for the number of retained words. -/
namespace MSSC.Pack
open Covering.Quota

variable {c n h k : Nat}

theorem count_ratio (c n k : Nat) (le : k < n) :
    count c n (k+1)*((k+1)*(c+1)) = count c n k*(n-k) := by
  obtain _|n := n
  · omega
  have e := (take_mul_succ n k).trans (skip_mul n k).symm
  have eq : n+1-k = (n+1-(k+1))+1 := by omega
  unfold count
  conv => rhs; lhs; rhs; rhs; rw [eq]
  rw [Nat.pow_succ]
  calc
    _ = ways (n+1) (k+1)*(k+1)*((c+1)^(n+1-(k+1))*(c+1)) := by ac_rfl
    _ = _ := by rw [e]; ac_rfl

theorem count_up (mean : n = h*(c+2)) (hk : k < h) :
    count c n k ≤ count c n (k+1) := by
  have le := Nat.mul_le_mul_right (c+2) hk
  rw [Nat.mul_add (k+1) (c+1) 1, Nat.mul_one] at le
  have e := count_ratio c n k (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos c))
  rw [e]
  exact Nat.mul_le_mul_left _ (show (k+1)*(c+1) ≤ n-k by omega)

theorem count_down (mean : n = h*(c+2)) (hk : h ≤ k) :
    count c n (k+1) ≤ count c n k := by
  by_cases le : k < n
  · have u := Nat.mul_le_mul_right (c+2) hk
    rw [Nat.mul_add k (c+1) 1, Nat.mul_one] at u
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos c))
    rw [count_ratio c n k le]
    exact Nat.mul_le_mul_left _ (show n-k ≤ (k+1)*(c+1) by rw [Nat.succ_mul]; omega)
  · simp [count,(ways_zero n (k+1)).mpr (by omega)]

theorem count_mode (mean : n = h*(c+2)) (k : Nat) : count c n k ≤ count c n h := by
  by_cases le : h ≤ k
  · induction le with
    | refl => exact Nat.le_refl _
    | step le ih => exact Nat.le_trans (count_down mean le) ih
  · have aux : ∀ a b : Nat, a ≤ b → b ≤ h → count c n a ≤ count c n b := by
      intro a b hab
      induction hab with
      | refl => intro; exact Nat.le_refl _
      | step hab ih =>
        intro le
        exact Nat.le_trans (ih (by omega)) (count_up mean le)
    exact aux k h (by omega) (Nat.le_refl _)

def mass (c n k : Nat) := ((List.range k).map (count c n)).sum

theorem mass_succ (c n k : Nat) : mass c n (k+1) = mass c n k + count c n k := by
  simp [mass,List.range_succ]

theorem mass_prefix (c n k : Nat) (le : k ≤ n) :
    mass c (n+1) (k+1) = mass c n (k+1)*(c+1)+mass c n k := by
  induction k with
  | zero => simp [mass,count_zero,Nat.pow_succ]
  | succ k ih =>
    rw [mass_succ,ih (by omega),count_succ c n k le]
    rw [mass_succ c n (k+1),mass_succ c n k,Nat.add_mul]
    grind

theorem mass_eq (c n : Nat) : mass c n (n+1) = (c+2)^n := by
  induction n with
  | zero => simp [mass,count_zero]
  | succ n ih =>
    rw [mass_succ,mass_prefix c n n (Nat.le_refl _),count_top,ih,Nat.pow_succ]
    have h := mass_succ c n n
    rw [count_top,ih] at h
    grind

theorem count_lower (mean : n = h*(c+2)) : (c+2)^n ≤ (n+1) * count c n h := by
  have aux : ∀ k, mass c n k ≤ k * count c n h := by
    intro k
    induction k with
    | zero => simp [mass]
    | succ k ih =>
      rw [mass_succ,Nat.succ_mul]
      exact Nat.add_le_add ih (count_mode mean k)
  rw [← mass_eq]
  exact aux _

end MSSC.Pack
