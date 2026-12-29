import ClockSpectra.ReflectDefs

/-! The sharp reflection example. Both stripes of the physical witness
produce the same block, which is then fixed on both inputs. -/
namespace ClockSpectra.Reflect
open Letter

/-- The expansion of a run of Y indices. -/
private def front : Nat → List Letter
  | 0 => []
  | n+1 => E :: Y :: E :: front n

private theorem front_length (n : Nat) : (front n).length = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [front,ih]; omega

private theorem source_length (m : Nat) : (table m X).length = m+3 := by
  rw [table]
  split <;> simp <;> omega

/-- Increasing the run in the source production by two adds one Y token
to either sweep, including the case with an initial eraser. -/
private theorem source_step (m n : Nat) (x : Bool) :
    sweep (table m) x (table (n+2) X) =
      [E,Y,E] ++ sweep (table m) x (table n X) := by
  rw [table,table]
  have h : (n+2)%2 = n%2 := by omega
  rw [h]
  split <;> cases x <;> simp only [List.replicate_succ, List.cons_append] <;> rfl

/-- A sweep of the front produces complete copies of the same Y block. -/
private theorem commute (m n : Nat) (x : Bool) (v : List Letter) :
    sweep (table m) x (front n) ++ ([E,Y,E] ++ v) =
      [E,Y,E] ++ (sweep (table m) x (front n) ++ v) := by
  induction n generalizing x with
  | zero => cases x <;> rfl
  | succ n ih =>
    cases x
    · exact ih true
    · exact congrArg (fun u : List Letter => [E,Y,E] ++ u) (ih false)

/-- Adding two copies in each of the two runs gives one new Y token
from each run. The table used for the sweep stays fixed in this induction. -/
private theorem expanded_step (m n : Nat) (x : Bool) :
    sweep (table m) x (front n ++ table n X) = front n ++ table m X := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => cases x <;> simp [table,front,sweep]
    | 1 => cases x <;> simp [table,front,sweep]
    | n+2 =>
      have step (v : List Letter) :
          sweep (table m) x (front (n+2) ++ v) =
            [E,Y,E] ++ sweep (table m) x (front n ++ v) := by
        cases x <;> rfl
      have recu := ih n (by omega)
      rw [sweep_append] at recu
      rw [step,sweep_append,source_step]
      change [E,Y,E] ++ (_ ++ ([E,Y,E] ++ _)) = [E,Y,E] ++ ([E,Y,E] ++ (front n ++ table m X))
      rw [← recu,commute]

private theorem witness_step (m : Nat) (x : Bool) :
    sweep (table m) x (witness m) = front m ++ table m X := by
  have aux (n : Nat) :
      sweep (table m) x (List.replicate (2*n) Y ++ [X,X,E]) = front n ++ table m X := by
    induction n with
    | zero => cases x <;> simp [table,front,sweep]
    | succ n ih =>
      rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ]
      change sweep (table m) x (Y :: Y :: (List.replicate (2*n) Y ++ [X,X,E])) = _
      cases x <;> simp [sweep,ih,front,table]
  exact aux m

theorem witness_correct (m : Nat) :
    (witness m).length = 2*m+3 ∧ Realizes (table m) (witness m) omegaMask := by
  have len : (witness m).length = 2*m+3 := by simp [witness]
  refine ⟨len,realizes_iff.mpr ⟨?_,?_⟩⟩
  · simp [parity,len,omegaMask]
  · intro x
    rw [witness_step]
    let w := front m ++ table m X
    have stay : ∀ xs, run (table m) w xs = w := by
      intro xs
      induction xs with
      | nil => rfl
      | cons b bs ih => rw [run,show sweep (table m) b w = w from expanded_step m m b,ih]
    refine ⟨⟨w.length,fun xs => ?_⟩,fun xs => ?_⟩
    · exact Nat.le_of_eq (congrArg List.length (stay xs))
    · rw [stay xs]
      simp [w,parity,front_length,source_length,shift,omegaMask]
      omega

end ClockSpectra.Reflect
