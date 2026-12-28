import DualColoring.Main

/-!
# Reindexing independent draws

Sum any natural-valued score over the entire assignment tree. Assigning
two distinct names commutes, and the two associated finite sums can be
interchanged. Moving the boundary between the two lists does not change
the assignment tree. Together these facts remove the witness ordering
from the statement of the error bound.
-/

namespace DualColoring
open Lean.Grind Sieve Detection

namespace Reindex

private theorem sum_append (l r : List Nat) : (l ++ r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

private theorem sum_flat {α : Type} (l : List α) (f : α → List Nat) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, sum_append, ih, List.map_cons, List.sum_cons]

private theorem sum_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_swap {α β : Type} (l : List α) (r : List β) (f : α → β → Nat) :
    (l.map fun x => (r.map fun y => f x y).sum).sum =
      (r.map fun y => (l.map fun x => f x y).sum).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction r with
    | nil => rfl
    | cons y r ih => simp [← ih]
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [sum_add]

private theorem count_sum {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = (l.map fun a => if p a then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.countP_cons, ih, List.map_cons, List.sum_cons, Nat.add_comm]

variable {F : Type} [CommSemiring F]

private def put (e : Edge) (x : F) (f : Edge → F) (k : Edge) : F :=
  if e = k then x else f k

omit [CommSemiring F] in
private theorem put_comm {a b : Edge} (h : a ≠ b) (x y : F) (f : Edge → F) :
    put a x (put b y f) = put b y (put a x f) := by
  funext k
  unfold put
  split <;> split <;> grind

private def tally (values : List F) : List Edge → ((Edge → F) → Nat) → Nat
  | [], score => score (fun _ => 0)
  | e :: es, score =>
    tally values es (fun f => (values.map fun x => score (put e x f)).sum)

private theorem tally_perm (values : List F) {a b : List Edge} (perm : a.Perm b)
    (nd : a.Nodup) (score : (Edge → F) → Nat) :
    tally values a score = tally values b score := by
  induction perm generalizing score with
  | nil => rfl
  | cons e p ih =>
    rw [tally, tally]
    exact ih (List.nodup_cons.mp nd).2 _
  | swap a b l =>
    have h : b ≠ a := fun eq =>
      (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl eq))
    simp only [tally]
    apply congrArg (tally values l)
    funext f
    rw [sum_swap]
    simp only [put_comm h]
  | trans p q left right =>
    exact (left nd score).trans (right (p.nodup nd) score)

private theorem tag_cons (e : Edge) (chosen outside : List Edge)
    (x : F) (xs ys : List F) :
    tagValue (e :: chosen) outside (x :: xs) ys =
      put e x (tagValue chosen outside xs ys) := by
  funext k
  rfl

private theorem single_tally (values : List F) (keys : List Edge)
    (score : (Edge → F) → Nat) :
    ((assignments values keys.length).map fun ys => score (tagValue keys [] ys [])).sum =
      tally values keys score := by
  induction keys generalizing score with
  | nil => simp [assignments, tally]; rfl
  | cons e es ih =>
    simp only [List.length_cons, assignments, List.map_flatMap, sum_flat,
      List.map_map, Function.comp_def, tag_cons, tally]
    exact ih (fun f => (values.map fun x => score (put e x f)).sum)

private theorem trial_tally (values : List F) (chosen outside : List Edge)
    (score : (Edge → F) → Nat) :
    ((trials values outside.length chosen.length).map fun pair =>
      score (tagValue chosen outside pair.2 pair.1)).sum =
      tally values (chosen ++ outside) score := by
  induction chosen generalizing score with
  | nil =>
    simp only [trials, List.length_nil, assignments, List.map_flatMap,
      sum_flat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.nil_append]
    exact single_tally values outside score
  | cons e es ih =>
    rw [List.cons_append, tally, ← ih]
    simp only [trials, List.length_cons, assignments, List.map_flatMap, sum_flat,
      List.map_map, Function.comp_def, tag_cons]

/-- Reindex all draws for any Boolean test on edge assignments. -/
theorem count_perm (values : List F) (chosen outside keys : List Edge)
    (hp : (chosen ++ outside).Perm keys) (nd : keys.Nodup)
    (p : (Edge → F) → Bool) :
    ((trials values outside.length chosen.length).countP fun pair =>
      p (tagValue chosen outside pair.2 pair.1)) =
    ((trials values 0 keys.length).countP fun pair =>
      p (tagValue keys [] pair.2 pair.1)) := by
  rw [count_sum, count_sum]
  let score := fun f => if p f then 1 else 0
  exact (trial_tally values chosen outside score).trans
    ((tally_perm values (hp.trans (by simp : keys.Perm (keys ++ [])))
      (hp.symm.nodup nd) score).trans (trial_tally values keys [] score).symm)

end Reindex

namespace Setup

variable {F R ι : Type} [CommSemiring F] [CommSemiring R] [DecidableEq F]
    {G : Graph} {N t : Nat} {a : Nat → F}

/-- A single canonical ordering of all edge names suffices on every
instance, regardless of the witness used in the counting proof. -/
theorem hits_canonical (D : Setup G N t a R ι) (values : List F)
    (chosen outside : List Edge) (hp : (chosen ++ outside).Perm (names N)) :
    D.hits values chosen outside = D.hits values (names N) [] :=
  Reindex.count_perm values chosen outside (names N) hp (names_nodup N)
    (fun f => decide (D.test f ≠ 0))

end Setup
end DualColoring
