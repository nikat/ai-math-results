import MSSC.PackDictionaryBuild

/-! A sorted block groups the payloads of each key consecutively. -/
namespace MSSC.Edition2.Sort

def lookup (xs : List Nat) (key u : Nat) :=
  (xs.filter fun x => x/2^u == key).map fun x => x % 2^u

theorem lookup_perm {xs ys : List Nat} (perm : xs.Perm ys) (key u : Nat) :
    (lookup xs key u).Perm (lookup ys key u) :=
  (perm.filter _).map _

theorem lookup_size (xs : List Nat) (key u : Nat) :
    (lookup xs key u).length = xs.countP (fun x => x / 2^u == key) := by
  simp only [lookup,List.length_map,List.countP_eq_length_filter]

theorem lookup_bound {xs : List Nat} {key u j : Nat} (lt : j < (lookup xs key u).length) :
    lower xs (key*2^u) + j < xs.length := by
  rw [lookup_size,← lower_interval] at lt
  have := lower_le_length xs ((key+1)*2^u)
  omega

theorem lookup_get {xs : List Nat} {key u j : Nat} (ok : xs.Pairwise (· ≤ ·))
    (lt : j < (lookup xs key u).length) :
    (lookup xs key u)[j]?.getD 0 = xs[lower xs (key*2^u)+j]?.getD 0 % 2^u := by
  induction xs generalizing j with
  | nil => simp [lookup] at lt
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ok
    by_cases small : x / 2^u < key
    · have cmp := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos u)).mp small
      have eq : lower (x::xs) (key*2^u) = lower xs (key*2^u)+1 :=
        List.countP_cons_of_pos (by simp [cmp])
      have tail : lookup (x::xs) key u = lookup xs key u := by
        simp [lookup,Nat.ne_of_lt small]
      rw [tail] at lt ⊢
      rw [eq,Nat.add_right_comm _ 1 j,List.getElem?_cons_succ]
      exact ih rest lt
    by_cases same : x / 2^u = key
    · have hi := (Nat.le_div_iff_mul_le (Nat.two_pow_pos u)).mp (Nat.le_of_eq same.symm)
      have zero : lower xs (key*2^u) = 0 :=
        List.countP_eq_zero.mpr fun y hy => by have := first y hy; simp; omega
      have eq : lower (x::xs) (key*2^u) = 0 :=
        (List.countP_cons_of_neg (by simp; omega)).trans zero
      have tail : lookup (x::xs) key u = x % 2^u :: lookup xs key u := by
        simp [lookup,same]
      rw [tail] at lt ⊢
      rw [eq,Nat.zero_add]
      cases j with
      | zero => rfl
      | succ j =>
        rw [List.getElem?_cons_succ,List.getElem?_cons_succ]
        simpa only [zero,Nat.zero_add] using ih rest (j:=j) (by simpa using lt)
    · have empty : (x::xs).filter (fun y => y/2^u == key) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        have le : x ≤ y := by
          rcases List.mem_cons.mp hy with rfl | h
          · exact Nat.le_refl _
          · exact first _ h
        have := Nat.div_le_div_right (c:=2^u) le
        simp; omega
      simp [lookup,empty] at lt

end MSSC.Edition2.Sort
