import MSSC.OrbitKernel

/-! Compute the free coordinates without enumerating the image of D.
The number of representatives is measured by an exact product identity,
so no division or full-rank assumption is needed. -/
namespace MSSC.RAM.Flow.OrbitK
open Covering

variable {n t : Nat} (S : Fin n → Bool)

def free : {t : Nat} → (Fin n → Bool) → (Mask.Addr t → Fin n → Bool) → Fin n → Bool
  | 0, s, _ => s
  | _+1, s, d =>
    match pivot s (col d) with
    | none => free s (rest d)
    | some p => free (clear s p) (reduced d p)

variable (D : Mask.Addr t → Fin n → Bool)

theorem free_sub (j : Fin n) (h : free S D j = true) : S j = true := by
  induction t generalizing S with
  | zero => exact h
  | succ t ih =>
    rw [free] at h
    cases e : pivot S (col D) with
    | none => rw [e] at h; exact ih S (rest D) h
    | some p =>
      rw [e] at h
      exact ((Bool.and_eq_true _ _).mp (ih (clear S p) (reduced D p) h)).1

theorem free_count (lin : Mask.LinearMask D) :
    2^wt (free S D) * 2^t = 2^wt S * kernel S D := by
  induction t generalizing S with
  | zero => rw [kernel_zero S D lin,free,Nat.pow_zero]
  | succ t ih =>
    rw [free,Nat.pow_succ,← Nat.mul_assoc]
    cases e : pivot S (col D) with
    | none =>
      rw [kernel_none S D lin e,← Nat.mul_assoc]
      exact congrArg (· * 2) (ih S _ (rest_linear D lin))
    | some p =>
      rw [kernel_some S D lin p e,wt_clear S p (pivot_some S _ e).1,
        Nat.pow_succ,Nat.mul_right_comm (2^wt (clear S p)) 2]
      exact congrArg (· * 2) (ih (clear S p) _ (reduced_linear D lin p))

/-- A mask vanishing at all selected pivots vanishes on the active set. -/
theorem determined (lin : Mask.LinearMask D) (a : Mask.Addr t)
    (h : ∀ j, S j = true → free S D j = false → D a j = false) :
    ∀ j, S j = true → D a j = false := by
  induction t generalizing S with
  | zero =>
    cases a
    exact fun j _ => Mask.mask_zero D lin j
  | succ t ih =>
    cases a with
    | cons b a =>
      rw [free] at h
      cases e : pivot S (col D) with
      | none =>
        rw [e] at h
        have eq (j) (hj : S j = true) : D (.cons b a) j = rest D a j := by
          rw [cons_eq D lin,pivot_none S (col D) e j hj,Bool.and_false,Mask.addBit]
        intro j hj
        rw [eq j hj]
        exact ih S _ (rest_linear D lin) a (fun i hi hf =>
          (eq i hi).symm.trans (h i hi hf)) j hj
      | some p =>
        rw [e] at h
        obtain ⟨hs,hp⟩ := pivot_some S (col D) e
        have off : free (clear S p) (reduced D p) p = false := by
          cases f : free (clear S p) (reduced D p) p with
          | false => rfl
          | true => have := free_sub _ _ _ f; simp [clear] at this
        have eq := (pivot_eq D lin p hp b a).mp (h p hs off)
        subst b
        apply (vanishes_iff S D _).mp
        apply (vanishes_cons S D lin p hs hp _ a).mpr
        refine ⟨rfl,(vanishes_iff _ _ _).mpr ?_⟩
        exact ih _ _ (reduced_linear D lin p) a fun j hj hf =>
          h j ((Bool.and_eq_true _ _).mp hj).1 hf

end MSSC.RAM.Flow.OrbitK
