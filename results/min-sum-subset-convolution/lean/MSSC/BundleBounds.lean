import MSSC.BundlePart

/-! Bound the genuine and moving capacities by adding the contributions
of the individual splits, including repeated occurrences. -/
namespace MSSC.Covering.Bundle
open Tier Mixed ExactFilter RAM.Flow

variable {n K J t L : Nat} {r : Roles} {ps : List (Part n)}

theorem Uniform.capacity_le (uniform : Uniform ps r K) (nonempty : ps ≠ []) :
    K ≤ 2^n := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ps nonempty
  rw [← (uniform p hp).2.2]
  exact p.plan.capacity_le p.field

theorem Uniform.capacity_pos (uniform : Uniform ps r K) (nonempty : ps ≠ []) :
    0 < K := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ps nonempty
  rw [← (uniform p hp).2.2]
  exact p.plan.capacity_pos p.field

private theorem flat_bound {α δ : Type} (xs : List α) (ys : α → List δ) {K B : Nat}
    (each : ∀ x ∈ xs, K*(ys x).length ≤ B) :
    K*(xs.flatMap ys).length ≤ B*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,Nat.mul_add,List.length_cons,Nat.mul_succ,
      Nat.add_comm (B*xs.length)]
    exact Nat.add_le_add (each x List.mem_cons_self)
      (ih (fun y hy => each y (List.mem_cons_of_mem _ hy)))

variable (β k : Nat) (f g h : Table n)

theorem genuine_cap (uniform : Uniform ps r K) :
    (genuine β k f g h ps r K).cap ≤ 2^(2*n)*ps.length := by
  change K*(ps.flatMap Part.active).length ≤ _
  apply flat_bound
  intro p hp
  rw [← (uniform p hp).2.2]
  exact ScoreK.genuine_cap_whole p.plan p.field p.opened p.maps β k f g h (uniform p hp).2.1

theorem moving_cap {i : Nat} (small : ∀ p ∈ ps, (p.maps i).bits ≤ t) :
    (pool β k f g h ps i).cap ≤ 2^(t+2*n)*ps.length := by
  change (ps.flatMap fun p => (p.pool β k f g h i).events).length ≤ _
  rw [← Nat.one_mul (List.length _)]
  apply flat_bound
  intro p hp
  rw [Nat.one_mul]
  exact Nat.le_trans (ScoreK.moving_cap_le p.plan p.field p.opened p.maps β k f g h i)
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (small p hp) _))

theorem caps (uniform : Uniform ps r K) (len : ps.length ≤ 2^L)
    (small : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t) :
    ∀ P ∈ genuine β k f g h ps r K :: movers β k f g h ps J, P.cap ≤ 2^(t+2*n+L) := by
  intro P hp
  rw [Nat.pow_add 2 (t+2*n) L]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ len)
  rcases List.mem_cons.mp hp with rfl | hm
  · exact Nat.le_trans (genuine_cap β k f g h uniform)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  exact moving_cap β k f g h (fun p hp => small p hp i (List.mem_range.mp hi))

end MSSC.Covering.Bundle
