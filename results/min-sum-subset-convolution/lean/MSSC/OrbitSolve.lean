import MSSC.OrbitFree

/-! Reduce a requested word to its orbit representative. The solver
returns the address of the shift to perform on the original word. -/
namespace MSSC.RAM.Flow.OrbitK
open Covering

variable {n t : Nat} (S : Fin n → Bool)

def adjust (I v : Fin n → Bool) (p j : Fin n) :=
  Mask.addBit (I p && v j) (I j)

def solve : {t : Nat} → (Fin n → Bool) → (Mask.Addr t → Fin n → Bool) →
    (Fin n → Bool) → Mask.Addr t
  | 0, _, _, _ => .nil
  | _+1, s, d, i =>
    match pivot s (col d) with
    | none => .cons false (solve s (rest d) i)
    | some p =>
      let a := solve (clear s p) (reduced d p) (adjust i (col d) p)
      .cons (Mask.addBit (i p) (rest d a p)) a

private theorem bit_eq (b q v r x : Bool) :
    Mask.addBit (Mask.addBit (Mask.addBit b q && v) r) x =
    Mask.addBit (Mask.addBit (q && v) r) (Mask.addBit (b && v) x) := by
  cases b <;> cases q <;> cases v <;> cases r <;> cases x <;> rfl

variable (D : Mask.Addr t → Fin n → Bool) (lin : Mask.LinearMask D)
    (I : Fin n → Bool)

include lin

theorem solve_correct (j : Fin n) (hj : S j = true)
    (h : Mask.addBit (D (solve S D I) j) (I j) = true) :
    free S D j = true := by
  induction t generalizing S I with
  | zero => exact hj
  | succ t ih =>
    rw [solve] at h
    rw [free]
    cases e : pivot S (col D) with
    | none =>
      rw [e] at h
      exact ih S (rest D) (rest_linear D lin) I hj h
    | some p =>
      rw [e] at h
      let A := adjust I (col D) p
      let a := solve (clear S p) (reduced D p) A
      change Mask.addBit (D (.cons (Mask.addBit (I p) (rest D a p)) a) j) (I j) = true at h
      rw [cons_eq D lin,bit_eq,← reduced_eq D lin p] at h
      by_cases same : j = p
      · subst j
        have zero := (pivot_eq D lin p (pivot_some S _ e).2 _ a).mpr rfl
        rw [← show D (.cons (rest D a p) a) p = reduced D p a p from rfl,zero,
          (pivot_some S _ e).2,Bool.and_true] at h
        cases eq : I p <;> simp [eq,Mask.addBit] at h
      exact ih (clear S p) (reduced D p) (reduced_linear D lin p) A
        (by simp [clear,same,hj]) h

end MSSC.RAM.Flow.OrbitK
