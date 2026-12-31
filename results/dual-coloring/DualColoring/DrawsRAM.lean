import DualColoring.Scale

/-!
# Addressing the random tape and padding independent samples

Tags use the position of the first occurrence of their key. For a residual
graph on N vertices the required prefix has length at most N². Appending
arbitrary extra draws multiplies both the sample count and the acceptance
count by exactly the same factor.
-/

namespace DualColoring.RAM
open Lean.Grind Sieve Detection

theorem tag_at {F : Type} [CommSemiring F] (keys : List Edge) (e : Edge) (xs : List F) :
    tagValue keys [] xs [] e = if e ∈ keys then xs[keys.idxOf e]?.getD 0 else 0 := by
  induction keys generalizing xs with
  | nil => rw [if_neg List.not_mem_nil]; rfl
  | cons a keys ih =>
    change (if a = e then xs.headD 0 else tagValue keys [] xs.tail [] e) = _
    by_cases h : a = e
    · subst a
      rw [if_pos rfl, if_pos List.mem_cons_self]
      cases xs <;> simp
    · rw [if_neg h, ih, List.idxOf_cons, show (a == e) = false by simp [h]]
      simp only [List.mem_cons, Ne.symm h, false_or, Bool.false_eq_true, ↓reduceIte, List.getElem?_tail]

theorem tag_take {F : Type} [CommSemiring F] (keys : List Edge) (xs : List F) :
    tagValue keys [] xs [] = tagValue keys [] (xs.take keys.length) [] := by
  funext e
  rw [tag_at, tag_at]
  by_cases h : e ∈ keys
  · rw [if_pos h, if_pos h, List.getElem?_take, if_pos (List.idxOf_lt_length_of_mem h)]
  · rw [if_neg h, if_neg h]

theorem names_le (n : Nat) : (names n).length ≤ n*n := by
  induction n with
  | zero => simp [names]
  | succ n ih =>
    have eq : names (n+1) = names n ++ (List.range n).map (n, ·) := by
      unfold names
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [eq, List.length_append, List.length_map, List.length_range,
      Nat.succ_mul, Nat.mul_succ]
    omega

variable {F : Type}

theorem draw_length {values : List F} {m : Nat} {xs : List F}
    (h : xs ∈ assignments values m) : xs.length = m := by
  induction m generalizing xs with
  | zero => simp [assignments] at h; simp [h]
  | succ m ih =>
    rw [assignments] at h
    obtain ⟨ys,hy,hs⟩ := List.mem_flatMap.mp h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
    rw [List.length_cons, ih hy]

private theorem split_draws (values : List F) (m d : Nat) :
    assignments values (d+m) = (assignments values d).flatMap
      (fun tail => (assignments values m).map (fun xs => xs ++ tail)) := by
  induction m with
  | zero => simp [assignments]
  | succ m ih =>
    rw [Nat.add_succ, assignments, ih, assignments, List.flatMap_assoc]
    simp only [List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def,
      List.cons_append]

/-- The prefix test gives the same count in every suffix fiber. -/
theorem pad_count (values : List F) {m n : Nat} (le : m ≤ n) (p : List F → Bool)
    (same : ∀ xs, p xs = p (xs.take m)) :
    (assignments values n).countP p =
      values.length^(n-m) * (assignments values m).countP p := by
  have per (tail : List F) :
      ((assignments values m).map (fun xs => xs ++ tail)).countP p =
        (assignments values m).countP p := by
    rw [List.countP_map]
    apply List.countP_congr
    intro xs h
    rw [Function.comp_apply, same (xs ++ tail), ← draw_length h, List.take_left]
  have total (tails : List (List F)) :
      (tails.flatMap (fun tail => (assignments values m).map (fun xs => xs ++ tail))).countP p =
        tails.length * (assignments values m).countP p := by
    induction tails with
    | nil => simp
    | cons t ts ih =>
      rw [List.flatMap_cons, List.countP_append, per, ih, List.length_cons,
        Nat.succ_mul, Nat.add_comm]
  have eq := split_draws values m (n-m)
  rw [Nat.sub_add_cancel le] at eq
  rw [eq, total, assignments_length]

theorem pad_hits (values : List F) {m n : Nat} (le : m ≤ n) (p : List F → Bool)
    (same : ∀ xs, p xs = p (xs.take m))
    (hit : 128 * ((assignments values m).length - (assignments values m).countP p) <
      (assignments values m).length)
    (pos : 0 < values.length) :
    128 * ((assignments values n).length - (assignments values n).countP p) <
      (assignments values n).length := by
  have size : (assignments values n).length =
      values.length^(n-m) * (assignments values m).length := by
    rw [assignments_length, assignments_length, ← Nat.pow_add, Nat.sub_add_cancel le]
  rw [size, pad_count values le p same, ← Nat.mul_sub, Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left hit (Nat.pow_pos pos)

end DualColoring.RAM
