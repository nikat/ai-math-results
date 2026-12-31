import Std

namespace MSSC.RAM.Flow.OrbitK

variable {n : Nat} (S : Fin n → Bool)

def wt := (List.finRange n).countP S

def clear (p j : Fin n) := S j && decide (j ≠ p)

private theorem count_clear (p : Fin n) (h : S p = true)
    (xs : List (Fin n)) (nd : xs.Nodup) (hp : p ∈ xs) :
    xs.countP S = xs.countP (clear S p) + 1 := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons,List.countP_cons]
    by_cases eq : x = p
    · subst x
      have same : xs.countP S = xs.countP (clear S p) :=
        List.countP_congr fun j hj => by
          have ne : j ≠ p := fun he => miss (he ▸ hj)
          simp [clear,ne]
      rw [same]
      simp [clear,h]
    · have found := (List.mem_cons.mp hp).resolve_left (Ne.symm eq)
      rw [ih nd found,show clear S p x = S x by simp [clear,eq]]
      omega

theorem wt_clear (p : Fin n) (h : S p = true) : wt S = wt (clear S p) + 1 :=
  count_clear S p h _ (List.nodup_finRange n) (List.mem_finRange p)

theorem wt_le : wt S ≤ n := by
  simpa only [wt,List.length_finRange] using
    (List.countP_le_length (p:=S) (l:=List.finRange n))

def pivot (v : Fin n → Bool) := (List.finRange n).find? (fun j => S j && v j)

theorem pivot_some (v : Fin n → Bool) {p : Fin n} (h : pivot S v = some p) :
    S p = true ∧ v p = true :=
  Bool.and_eq_true _ _ |>.mp (List.find?_some (p:=fun j => S j && v j) h)

theorem pivot_none (v : Fin n → Bool) (h : pivot S v = none) (j : Fin n)
    (hj : S j = true) : v j = false := by
  have none := List.find?_eq_none.mp h j (List.mem_finRange j)
  simpa [hj] using none

end MSSC.RAM.Flow.OrbitK
