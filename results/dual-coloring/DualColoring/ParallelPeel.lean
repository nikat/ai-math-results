import DualColoring.Peel

/-!
# Simultaneous low-degree deletions

A round removes every vertex of degree below the fixed color limit. Both
the sequential and parallel rules preserve every sublist already satisfying
the degree lower bound. Thus after as many rounds as vertices the remaining
list agrees with the original ordered deletion routine.
-/

namespace DualColoring.Graph

variable (G : Graph) (V : List Nat) (r : Nat)

def live : Nat → Nat → Bool
  | 0, _ => true
  | k+1, u => live k u && decide (r ≤ G.degree (V.filter (live k)) u)

def roundList (k : Nat) := V.filter (G.live V r k)

theorem round_zero : G.roundList V r 0 = V := by
  exact List.filter_eq_self.mpr (fun _ _ => rfl)

theorem round_succ (k : Nat) :
    G.roundList V r (k+1) = (G.roundList V r k).filter
      (fun u => decide (r ≤ G.degree (G.roundList V r k) u)) := by
  simp only [roundList, List.filter_filter, live, Bool.and_comm]
  rfl

private theorem round_stable (k : Nat) :
    (∀ x ∈ G.roundList V r k, r ≤ G.degree (G.roundList V r k) x) ∨
      (G.roundList V r k).length + k ≤ V.length := by
  induction k with
  | zero => exact .inr (by rw [round_zero]; omega)
  | succ k ih =>
    have sub : (G.roundList V r (k+1)).Sublist (G.roundList V r k) := by
      rw [round_succ]; exact List.filter_sublist
    by_cases h : G.roundList V r (k+1) = G.roundList V r k
    · left
      rw [h]
      have done := (G.round_succ V r k).symm.trans h
      exact fun x hx => of_decide_eq_true (List.filter_eq_self.mp done x hx)
    · have lt : (G.roundList V r (k+1)).length < (G.roundList V r k).length :=
        Nat.lt_of_not_ge (fun ge => h (sub.eq_of_length_le ge))
      have ub := ih.resolve_left fun stable => h ((G.round_succ V r k).trans
        (List.filter_eq_self.mpr fun x hx => decide_eq_true (stable x hx)))
      right
      omega

private theorem stable_in_round {S : List Nat} (sub : S.Sublist V)
    (ok : ∀ x ∈ S, r ≤ G.degree S x) (k : Nat) : S.Sublist (G.roundList V r k) := by
  induction k with
  | zero => rwa [round_zero]
  | succ k ih =>
    let p := fun x => decide (r ≤ G.degree (G.roundList V r k) x)
    have keep : S.filter p = S := List.filter_eq_self.mpr fun x hx =>
      decide_eq_true (Nat.le_trans (ok x hx) (ih.filter (G.adj x)).length_le)
    rw [round_succ]
    exact keep ▸ ih.filter p

private theorem stable_in_peel (V : List Nat) {S : List Nat} (sub : S.Sublist V)
    (ok : ∀ x ∈ S, r ≤ G.degree S x) : S.Sublist (G.peel V r) := by
  rw [peel]
  split
  next => exact sub
  next u h =>
    have hu : G.degree V u < r := by simpa using List.find?_some h
    have notMem : u ∉ S := fun m => Nat.not_le_of_gt hu
      (Nat.le_trans (ok u m) (sub.filter (G.adj u)).length_le)
    have sub' := sub.erase u
    rw [List.erase_of_not_mem notMem] at sub'
    have lt := (List.perm_cons_erase (List.mem_of_find?_eq_some h)).length_eq
    rw [List.length_cons] at lt
    exact stable_in_peel (V.erase u) sub' ok
termination_by V.length
decreasing_by simp only [List.length_cons] at *; omega

theorem peel_parallel (nd : V.Nodup) :
    G.peel V r = V.filter (G.live V r V.length) := by
  obtain ⟨sub, _, ok⟩ := G.peel_correct nd r
  have main := G.stable_in_round V r sub ok V.length
  have good : ∀ x ∈ G.roundList V r V.length, r ≤ G.degree (G.roundList V r V.length) x := by
    rcases G.round_stable V r V.length with stable | size
    · exact stable
    · have nil := List.eq_nil_of_length_eq_zero
        (show (G.roundList V r V.length).length = 0 by omega)
      simp [nil]
  have rev := G.stable_in_peel r V (S := G.roundList V r V.length) List.filter_sublist good
  exact main.eq_of_length_le rev.length_le

end DualColoring.Graph
