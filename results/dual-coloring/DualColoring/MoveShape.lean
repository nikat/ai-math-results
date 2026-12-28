import DualColoring.LinearMoves

/-!
# The row-access schedule is independent of scalar inputs

Changing the field points changes instruction operands only. It leaves the
complete sequence of source and destination row pairs unchanged.
-/
namespace DualColoring.Square.Move
open Lean.Grind

variable {F : Type} [Field F]

private theorem adjacent_shape (i n : Nat) (a b : F) :
    (adjacent a i n).map (fun m => (m.i,m.j)) =
      (adjacent b i n).map (fun m => (m.i,m.j)) := by
  induction n generalizing i <;> simp [adjacent, *]

omit [Field F] in
private theorem pivot_shape (w w' : F → F × F) (j i : Nat)
    {us vs : List F} (h : us.length = vs.length) :
    (pivot w j i us).map (fun m => (m.i,m.j)) =
      (pivot w' j i vs).map (fun m => (m.i,m.j)) := by
  induction us generalizing i vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons => simp at h
  | cons u us ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      simp only [pivot, List.map_cons]
      rw [ih _ (Nat.succ.inj h)]

private theorem compile_shape_aux (d : Bool) (i : Nat)
    {us vs : List F} (h : us.length = vs.length)
    {t s : List (Move F)}
    (hs : t.map (fun m => (m.i,m.j)) = s.map (fun m => (m.i,m.j))) :
    (compile d i us t).map (fun m => (m.i,m.j)) =
      (compile d i vs s).map (fun m => (m.i,m.j)) := by
  induction us generalizing i vs t s with
  | nil =>
    cases vs with
    | nil => exact hs
    | cons => simp at h
  | cons u us ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      have len := Nat.succ.inj h
      have ne : (adjacent u i us.length).map (fun m => (m.i,m.j)) =
          (adjacent v i vs.length).map (fun m => (m.i,m.j)) := by
        rw [len, adjacent_shape _ _ u v]
      cases d with
      | false =>
        simp only [compile, Bool.false_eq_true, ↓reduceIte, List.map_append,
            List.map_reverse, ne]
        apply congrArg
        exact ih _ len (by rw [List.map_append, List.map_append, hs,
          pivot_shape (merge u) (merge v) i (i+1) len])
      | true =>
        simp only [compile, ↓reduceIte, List.map_append,
          pivot_shape (divide u) (divide v) i (i+1) len]
        apply congrArg
        exact ih _ len (by rw [List.map_append, List.map_append, hs, ne])

theorem compile_shape (d : Bool) (i : Nat) {us vs : List F}
    (h : us.length = vs.length) :
    (compile d i us []).map (fun m => (m.i,m.j)) =
      (compile d i vs []).map (fun m => (m.i,m.j)) :=
  compile_shape_aux d i h rfl

end DualColoring.Square.Move
