import Std

/-! Sequential batches. A zero cap is interpreted as one, so that each
nonempty step consumes at least its first entry. -/
namespace MSSC.RAM.Flow.OrbitK

variable {α : Type} (cap : Nat)

def pools : List α → List (List α)
  | [] => []
  | x :: xs => (x :: xs.take (cap-1)) :: pools (xs.drop (cap-1))
termination_by xs => xs.length
decreasing_by simp only [List.length_cons,List.length_drop]; omega

variable (xs : List α)

theorem pools_flatten : (pools cap xs).flatten = xs := by
  fun_induction pools cap xs with
  | case1 => simp
  | case2 x xs ih =>
    rw [List.flatten_cons,ih,List.cons_append,List.take_append_drop]

theorem pool_size (h : 0 < cap) (p : List α) (hp : p ∈ pools cap xs) : p.length ≤ cap := by
  fun_induction pools cap xs with
  | case1 => simp at hp
  | case2 x xs ih =>
    rw [List.mem_cons] at hp
    rcases hp with rfl | ht
    · rw [List.length_cons,List.length_take]
      omega
    · exact ih ht

theorem pools_length (h : 0 < cap) : (pools cap xs).length * cap < xs.length + cap := by
  fun_induction pools cap xs with
  | case1 => simpa using h
  | case2 x xs ih =>
    rw [List.length_cons,List.length_cons,Nat.succ_mul]
    by_cases small : xs.length ≤ cap-1
    · rw [List.drop_eq_nil_of_le small,pools,List.length_nil,Nat.zero_mul]
      omega
    · rw [List.length_drop] at ih
      omega

theorem pool_nodup (nd : xs.Nodup) (p : List α) (hp : p ∈ pools cap xs) : p.Nodup := by
  rw [←pools_flatten cap xs,List.nodup_iff_pairwise_ne,List.pairwise_flatten] at nd
  exact nd.1 p hp

theorem pool_unique (nd : xs.Nodup) {p q : List α} (hp : p ∈ pools cap xs)
    (hq : q ∈ pools cap xs) {x : α} (xp : x ∈ p) (xq : x ∈ q) : p = q := by
  rw [←pools_flatten cap xs,List.nodup_iff_pairwise_ne,List.pairwise_flatten] at nd
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hq
  have dis := List.pairwise_iff_getElem.mp nd.2
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · exact False.elim (dis i j hi hj lt x xp x xq rfl)
  · rfl
  · exact False.elim (dis j i hj hi gt x xq x xp rfl)

end MSSC.RAM.Flow.OrbitK
