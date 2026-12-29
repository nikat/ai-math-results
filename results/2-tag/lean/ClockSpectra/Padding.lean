import ClockSpectra.NoneraseProjection
import ClockSpectra.Extremum

/-!
# Projection through a closed doubling letter

A deleted block consists of two copies of e. In the full table it keeps
its length on every input, and it never changes the phase of what follows.
Hence the excess length over a fixed projected state is an additive offset.
-/
namespace ClockSpectra.NonErase
open Profile

abbrev W := List (Fin 3)
variable {P : Rules} {e : Fin 3} {u v : W}

inductive Pad (e : Fin 3) : W → W → Prop
  | nil : Pad e [] []
  | keep (i : Fin 3) {u v : W} (h : Pad e u v) : Pad e (i::u) (i::v)
  | skip {u v : W} (h : Pad e u v) : Pad e (e::e::u) v

theorem Pad.same (e : Fin 3) (w : W) : Pad e w w := by
  induction w with
  | nil => exact .nil
  | cons i w ih => exact .keep i ih

theorem Pad.left (h : Pad e u v) (w : W) : Pad e (w ++ u) (w ++ v) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact .keep i ih

theorem Pad.step (he : P e = [e,e]) (h : Pad e u v) (x : Bool) :
    Pad e (sweep P x u) (sweep (project P e) x v) ∧
    (sweep P x u).length + v.length = u.length + (sweep P x v).length := by
  induction h generalizing x with
  | nil => exact ⟨.nil,rfl⟩
  | keep i h ih =>
    cases x
    · simp only [sweep,Bool.false_eq_true,ite_false,List.length_append,List.length_cons]
      constructor
      · unfold project
        by_cases hi : i = e
        · subst i
          rw [he,ite_eq_left rfl,List.nil_append]
          exact .skip (ih true).1
        · rw [ite_eq_right hi]
          exact (ih true).1.left _
      · have := (ih true).2
        omega
    · exact ⟨(ih false).1,by simp only [sweep,ite_true,List.length_cons];have := (ih false).2;omega⟩
  | skip h ih =>
    have swap (x : Bool) (w) : sweep P x (e::e::w) = [e,e] ++ sweep P x w := by
      cases x <;> simp [sweep,he]
    rw [swap]
    refine ⟨.skip (ih x).1, ?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    have := (ih x).2
    omega

theorem Pad.path (he : P e = [e,e]) (h : Pad e u v) (xs : List Bool) :
    Pad e (run P u xs) (run (project P e) v xs) := by
  induction xs generalizing u v with
  | nil => exact h
  | cons x xs ih => exact ih (h.step he x).1

theorem Pad.gain (he : P e = [e,e]) (h : Pad e u v) (xs : List Bool) :
    (run P u xs).length + v.length = u.length + (run P v xs).length := by
  induction xs generalizing u v with
  | nil => simp [run]
  | cons x xs ih =>
    have hh := (h.step he x).2
    have hx := ih (u := sweep P x u) (v := sweep P x v) (by
      clear ih hh
      induction h generalizing x with
      | nil => exact .nil
      | keep i h ih =>
        cases x
        · exact (ih true).left _
        · exact ih false
      | skip h ih =>
        cases x <;> simp only [sweep,Bool.false_eq_true,ite_false,ite_true,he] <;>
          exact .skip (ih _))
    simp only [run]
    omega


theorem Pad.le (h : Pad e u v) : v.length ≤ u.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | keep _ _ ih => exact Nat.succ_le_succ ih
  | skip _ ih => exact Nat.le_trans ih (by simp;omega)

theorem chain (P : Rules) (w : W) (xs ys) :
    run P w (xs ++ ys) = run P (run P w xs) ys := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem length_gain (he : P e = [e,e]) (w : W) (xs ys : List Bool) :
    (run P w (xs ++ ys)).length + (run (project P e) w xs).length =
      (run P w xs).length + (run P (run (project P e) w xs) ys).length := by
  rw [chain]
  exact ((Pad.same e w).path he xs).gain he ys

/-- Any projected cycle reached by a bounded word has zero excess length.
Maximize the length in the fibre of the start of the cycle. -/
theorem cycle_eq (he : P e = [e,e]) {w : W} (hb : Bounded P w)
    {xs ys : List Bool} (hr : run (project P e) w xs = run (project P e) w (xs ++ ys)) :
    (run P w xs).length = (run P w (xs ++ ys)).length := by
  let u := run (project P e) w xs
  have loop : run (project P e) u ys = u := by
    simpa [chain,u] using hr.symm
  have low : u.length ≤ (run P u ys).length := by simpa only [loop] using ((Pad.same e u).path he ys).le
  obtain ⟨B,h⟩ := hb
  let fibre := fun n => ∃ zs, run (project P e) w zs = u ∧ B - (run P w zs).length = n
  obtain ⟨k,⟨zs,hz,hk⟩,hmin⟩ := minimum_exists (S := fibre) ⟨_,xs,rfl,rfl⟩
  have hle := hmin _ (show fibre (B - (run P w (zs ++ ys)).length) from
    ⟨zs ++ ys,by rw [chain,hz,loop],rfl⟩)
  have heq := length_gain he w zs ys
  rw [hz] at heq
  have hf := length_gain he w xs ys
  change (run P w (xs ++ ys)).length + u.length = (run P w xs).length +
    (run P u ys).length at hf
  specialize h (zs ++ ys)
  omega

end ClockSpectra.NonErase
