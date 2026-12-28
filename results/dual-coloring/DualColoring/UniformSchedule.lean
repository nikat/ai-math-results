import DualColoring.UniformInverse
import DualColoring.LinearMoves

/-!
# Generating the Vandermonde schedule on encoded points

All row indices and scalar operands are natural numbers. A pivot divides
by an encoded field element using a binary powering chain of logarithmic
length. A zero denominator returns the encoded zero.
-/

namespace DualColoring.Uniform
open Lean.Grind Lean.Grind.Semiring Binary RAM RAM.Word Square

/-- Encode only the scalar portions of an abstract row instruction. -/
def encodeMove (S : Supply) (m : Move S.carrier) : Move Nat :=
  ⟨m.i,m.j,enc S m.c,enc S m.d⟩

def near (one a i : Nat) : Nat → List (Move Nat)
  | 0 => []
  | n+1 => ⟨i,i+1,one,a⟩ :: near one a (i+1) n

private theorem near_eq (S : Supply) (a : S.carrier) (i n : Nat) :
    near (enc S 1) (enc S a) i n = (Move.adjacent a i n).map (encodeMove S) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [near, Move.adjacent, List.map_cons, ih]; rfl

def pivotRows (T : Ops) (z0 z1 : Nat) (d : Bool) (a j i : Nat) :
    List Nat → Work (List (Move Nat))
  | [] => tick 4 []
  | u :: us =>
    let r := pivotRows T z0 z1 d a j (i+1) us
    let sum := alu T false a u
    if d then
      let p := invert T z0 z1 sum
      ⟨⟨i,j,p.val,p.val⟩ :: r.val, r.cost + 24 + p.cost⟩
    else
      ⟨⟨i,j,sum,z1⟩ :: r.val, r.cost + 24⟩

private theorem pivotRows_cost (T : Ops) (z0 z1 : Nat) (d : Bool) (a j i : Nat)
    (us : List Nat) :
    (pivotRows T z0 z1 d a j i us).cost ≤ 4 + (28 + 32 * T.q.log2) * us.length := by
  induction us generalizing i with
  | nil => simp [pivotRows]
  | cons u us ih =>
    have := ih (i+1)
    have h : (invert T z0 z1 (alu T false a u)).cost ≤ 4 + 32 * T.q.log2 := by
      rw [invert_cost_log]
      split <;> omega
    cases d <;> simp only [pivotRows, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, Nat.mul_succ] <;> omega

private theorem pivotRows_eq (S : Supply) (d : Bool) (a : S.carrier) (j i : Nat)
    (us : List S.carrier) :
    (pivotRows (ops S) (enc S 0) (enc S 1) d (enc S a) j i (us.map (enc S))).val =
      (Move.pivot (if d then Move.divide a else Move.merge a) j i us).map (encodeMove S) := by
  induction us generalizing i with
  | nil => rfl
  | cons u us ih =>
    cases d <;> simp only [List.map_cons, pivotRows, alu_enc, Bool.false_eq_true,
      ↓reduceIte, ih, Move.pivot, Move.merge, Move.divide, encodeMove]
    rw [invert_eq]

/-- Compile both directions with a continuation. The per-pivot charge
covers list length, adjacent rows, reversal and two prefix appends.
No step traverses its continuation. -/
def schedule (T : Ops) (z0 z1 : Nat) (d : Bool) (i : Nat) :
    List Nat → List (Move Nat) → Work (List (Move Nat))
  | [], tail => tick 4 tail
  | a :: us, tail =>
    let p := pivotRows T z0 z1 d a i (i+1) us
    let n := near z1 a i us.length
    let before := if d then p.val else n.reverse
    let after := if d then n else p.val
    let r := schedule T z0 z1 d (i+1) us (after ++ tail)
    ⟨before ++ r.val, p.cost + 64*(us.length + 1) + r.cost⟩

theorem schedule_cost_log (T : Ops) (z0 z1 : Nat) (d : Bool) (i : Nat)
    (us : List Nat) (tail : List (Move Nat)) :
    (schedule T z0 z1 d i us tail).cost ≤ 128*(T.q.log2+1)*(us.length+1)^2 := by
  induction us generalizing i tail with
  | nil => simp [schedule]; omega
  | cons a us ih =>
    have p := pivotRows_cost T z0 z1 d a i (i+1) us
    rw [schedule, List.length_cons]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right p _) (ih _ _)) ?_
    have e : 128*(T.q.log2+1)*(us.length+1+1)^2 =
        128*(T.q.log2+1)*(us.length+1)^2 + 256*T.q.log2*us.length +
          256*us.length + 384*T.q.log2 + 384 := by grind
    rw [e, Nat.add_mul, Nat.mul_assoc 32, Nat.mul_assoc 256]
    omega

theorem schedule_cost (T : Ops) (z0 z1 : Nat) (d : Bool) (i : Nat)
    (us : List Nat) (tail : List (Move Nat)) :
    (schedule T z0 z1 d i us tail).cost ≤ 128*(T.q+1)*(us.length+1)^2 := by
  refine Nat.le_trans (schedule_cost_log T z0 z1 d i us tail) ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log2_le_self _)))

theorem schedule_eq (S : Supply) (d : Bool) (i : Nat)
    (us : List S.carrier) (tail : List (Move S.carrier)) :
    (schedule (ops S) (enc S 0) (enc S 1) d i
      (us.map (enc S)) (tail.map (encodeMove S))).val =
      (Move.compile d i us tail).map (encodeMove S) := by
  induction us generalizing i tail with
  | nil => rfl
  | cons a us ih =>
    cases d <;> simp only [List.map_cons, schedule, Move.compile, List.length_map,
      Bool.false_eq_true, ↓reduceIte, near_eq, pivotRows_eq, ← List.map_reverse, ← List.map_append]
    · rw [ih, List.map_append]
    · rw [ih, List.map_append]

theorem schedule_points (S : Supply) (d : Bool) (us : List Nat)
    (valid : ∀ j ∈ us, j < S.values.length) :
    (schedule (ops S) (enc S 0) (enc S 1) d 0 us []).val =
      (Move.compile d 0 (us.map (point S.values)) []).map (encodeMove S) := by
  have e : (us.map (point S.values)).map (enc S) = us := by
    rw [List.map_map, List.map_congr_left (f := enc S ∘ point S.values) (g := id)
      (fun i hi => enc_decode S (valid i hi)), List.map_id]
  simpa only [e,List.map_nil] using schedule_eq S d 0 (us.map (point S.values)) []

private theorem near_length (z1 a i n : Nat) : (near z1 a i n).length = n := by
  induction n generalizing i <;> simp [near, *]

private theorem pivotRows_length (T : Ops) (z0 z1 : Nat) (d : Bool) (a j i : Nat)
    (us : List Nat) : (pivotRows T z0 z1 d a j i us).val.length = us.length := by
  induction us generalizing i with
  | nil => rfl
  | cons u us ih => cases d <;> simp [pivotRows, ih]

theorem schedule_length (T : Ops) (z0 z1 : Nat) (d : Bool) (i : Nat)
    (us : List Nat) (tail : List (Move Nat)) :
    (schedule T z0 z1 d i us tail).val.length = us.length * (us.length - 1) + tail.length := by
  induction us generalizing i tail with
  | nil => simp [schedule]
  | cons a us ih =>
    have h : us.length * (us.length - 1) + us.length = us.length * us.length := by
      cases us.length <;> simp [Nat.mul_succ]
    cases d <;> simp only [schedule, Bool.false_eq_true, ↓reduceIte, List.length_append,
      ih, near_length, pivotRows_length, List.length_reverse, List.length_cons,
      Nat.add_sub_cancel, Nat.succ_mul] <;> omega

end DualColoring.Uniform
