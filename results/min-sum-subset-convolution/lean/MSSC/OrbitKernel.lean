import MSSC.OrbitStep
import MSSC.OrbitWeight
import MSSC.Donors

/-! Count the kernel of a mask on active coordinates. Eliminating a
zero column doubles its size. At a pivot each surviving tail has one
possible leading bit. The two rules hold also for singular maps. -/
namespace MSSC.RAM.Flow.OrbitK
open Covering

variable {n t : Nat} (S : Fin n → Bool)

def vanishes (D : Mask.Addr t → Fin n → Bool) (a : Mask.Addr t) : Bool :=
  (List.finRange n).all fun j => !S j || !D a j

theorem vanishes_iff (D : Mask.Addr t → Fin n → Bool) (a : Mask.Addr t) :
    vanishes S D a = true ↔ ∀ j, S j = true → D a j = false := by
  simp only [vanishes,List.all_eq_true,List.mem_finRange,forall_const]
  constructor
  · intro h j hj
    simpa [hj] using h j
  · intro h j
    cases e : S j with
    | false => rfl
    | true => simp [h j e]

def kernel (D : Mask.Addr t → Fin n → Bool) :=
  (addresses t).countP (vanishes S D)

theorem kernel_spec (D : MapSpec n) :
    kernel S D.D = D.kernel (mask fun i => !S i) := by
  rw [kernel,MapSpec.kernel,← List.countP_eq_length_filter]
  apply List.countP_congr
  intro a _
  simp only [vanishes_iff,decide_eq_true_eq,MapSpec.fixed,bitsOf,mask_bit,Bool.not_eq_false']

theorem kernel_zero (D : Mask.Addr 0 → Fin n → Bool) (lin : Mask.LinearMask D) :
    kernel S D = 1 := by
  have h : vanishes S D .nil = true :=
    (vanishes_iff S D _).mpr fun j _ => Mask.mask_zero D lin j
  simp [kernel,addresses,h]

variable (D : Mask.Addr (t+1) → Fin n → Bool) (lin : Mask.LinearMask D)

include lin

theorem kernel_none (none : pivot S (col D) = Option.none) :
    kernel S D = kernel S (rest D) * 2 := by
  have eq (b : Bool) : (vanishes S D ∘ Mask.Addr.cons b) = vanishes S (rest D) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    rw [Function.comp_apply,vanishes_iff,vanishes_iff]
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro hj
    rw [cons_eq D lin,pivot_none S (col D) none j hj,Bool.and_false,Mask.addBit]
  rw [kernel,addresses,List.countP_append,List.countP_map,List.countP_map,eq,eq,
    kernel,Nat.mul_two]

theorem vanishes_cons (p : Fin n) (hs : S p = true) (hp : col D p = true)
    (b : Bool) (a : Mask.Addr t) :
    vanishes S D (.cons b a) = true ↔
      b = rest D a p ∧ vanishes (clear S p) (reduced D p) a = true := by
  rw [vanishes_iff,vanishes_iff]
  constructor
  · intro h
    have hb := (pivot_eq D lin p hp b a).mp (h p hs)
    subst b
    exact ⟨rfl,fun j hj => h j ((Bool.and_eq_true _ _).mp hj).1⟩
  · rintro ⟨rfl,h⟩ j hj
    by_cases e : j = p
    · subst j
      exact (pivot_eq D lin p hp _ a).mpr rfl
    exact h j (by simp [clear,hj,e])

theorem kernel_some (p : Fin n) (found : pivot S (col D) = some p) :
    kernel S D = kernel (clear S p) (reduced D p) := by
  obtain ⟨hs,hp⟩ := pivot_some S (col D) found
  rw [kernel,addresses,List.countP_append,List.countP_map,List.countP_map,kernel]
  induction addresses t with
  | nil => rfl
  | cons a as ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons]
    simp only [Function.comp_apply,vanishes_cons S D lin p hs hp]
    cases rest D a p <;> simp <;> omega

end MSSC.RAM.Flow.OrbitK
