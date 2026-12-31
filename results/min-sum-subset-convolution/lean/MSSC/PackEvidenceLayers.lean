import MSSC.PackEvidenceUnion

/-! The six orders cover all legal cuts after sorting the three
populations as first, unused, second. Equal populations are allowed. -/
namespace MSSC.Edition2.Evidence
open Covering Mixed
variable {n : Nat}

theorem ones_class (w : Covering.Word n) (j : Tint) :
    ones n (classMask w j).val = (List.ofFn w).count j := by
  have aux (k : Nat) (le : k ≤ n) :
      ones k (classMask w j).val = ((List.ofFn w).take k).count j := by
    induction k with
    | zero => simp [ones,nsum]
    | succ k ih =>
      have ok : k < (List.ofFn w).length := by rw [List.length_ofFn];exact le
      have eq := classMask_bit w j ⟨k,le⟩
      rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at eq
      rw [List.take_succ_eq_append_getElem ok,List.count_append,List.count_singleton,
        List.getElem_ofFn,← ih (Nat.le_of_lt le)]
      simp only [beq_iff_eq]
      unfold ones
      rw [nsum]
      apply congrArg (Nat.add _)
      change (classMask w j).val / 2^k % 2 = 1 ↔ w ⟨k,le⟩ = j at eq
      split
      next h => exact eq.mpr h
      next h => have ne := mt eq.mp h; omega
  have eq := aux n (Nat.le_refl _)
  rw [List.take_of_length_le (by rw [List.length_ofFn]; exact Nat.le_refl _)] at eq
  exact eq

def orders : List Roles :=
  [sortRoles [],sortRoles [1],sortRoles [0,1,1],sortRoles [0,2],
    sortRoles [0,0,2],sortRoles [0,0,1]]

theorem chosen_mem (q : List Tint) : sortRoles q ∈ orders := by
  simp only [orders,List.mem_cons,List.not_mem_nil,or_false]
  rw [sortRoles]
  dsimp only
  split <;> split <;> try split
  all_goals solve
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem counts (w : List Tint) : w.count 0 + w.count 2 + w.count 1 = w.length := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rcases (show ∀ a : Tint, a = 0 ∨ a = 1 ∨ a = 2 by decide) j with rfl|rfl|rfl <;>
      simp only [List.count_cons,List.length_cons,beq_iff_eq] <;>
      simp <;> omega

theorem ordered_layers (c : Cut n) :
    ∃ r ∈ orders, let u := roleCut r c
                  ∃ a l b, a ≤ l ∧ l ≤ b ∧ a+l+b = n ∧
                    ones n u.2.val = a ∧ ones n (other u.1 u.2).val = b := by
  let q := List.ofFn (encode c)
  let r := sortRoles q
  let w := q.map r.tof
  have eq : w = List.ofFn (encode (roleCut r c)) := by rw [roleCut,encode_decode];exact List.map_ofFn
  have len : w.length = n := by rw [eq,List.length_ofFn]
  have ord := sortRoles_order q
  refine ⟨r,chosen_mem q,w.count 0,w.count 2,w.count 1,ord.1,ord.2,(counts w).trans len,?_,?_⟩
  · rw [eq,← ones_class,classMask_zero (roleCut_legal ..)]
  · rw [eq,← ones_class,classMask_one (roleCut_legal ..)]

end MSSC.Edition2.Evidence
