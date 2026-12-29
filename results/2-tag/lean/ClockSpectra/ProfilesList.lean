import ClockSpectra.Profile
import ClockSpectra.PrunePairs

/-! A finite enumeration independent of the lengths of the eraser runs. -/
namespace ClockSpectra.Profile
open Prune

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => [false,true].flatMap fun x => (words n).map (x :: ·)

theorem words_mem (w : Word) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    exact List.mem_flatMap.mpr ⟨a,by cases a <;> simp,List.mem_map.mpr ⟨w,ih,rfl⟩⟩

def rows (i j : Nat) : List Row :=
  ((words (i+j)).filter fun w => w.count false == i).flatMap fun w =>
    (List.range (i+j+1)).flatMap fun k =>
      [false,true].map fun x => ⟨x,w.take k,w.drop k⟩

def profiles (i j k l : Nat) : List Pair :=
  (rows i j).flatMap fun a => (rows k l).map fun b => ⟨a,b⟩

theorem counts (u : List (Fin 3)) (x : Bool) :
    (trim u).count x = u.count (idx x) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    unfold trim at *
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      cases x <;> simp [List.count_cons,ih] <;> decide

theorem stripe_counts (w : List (Fin 3)) (i : Fin 3) :
    (stripe false w).count i + (stripe true w).count i = w.count i := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [stripe,Bool.false_eq_true,ite_false,ite_true,List.count_cons]
    omega

theorem rows_complete (w : List (Fin 3)) : row w ∈ rows (w.count 0) (w.count 1) := by
  let a := trim (stripe false w)
  let b := trim (stripe true w)
  have cnt (x : Bool) : (a ++ b).count x = w.count (idx x) := by
    rw [List.count_append,counts,counts,stripe_counts]
  have length (u : Word) : u.length = u.count false + u.count true := by
    induction u with
    | nil => rfl
    | cons x u ih => cases x <;> simp [ih] <;> omega
  have len : (a ++ b).length = w.count 0 + w.count 1 := by
    rw [length,cnt,cnt]; rfl
  have mem := words_mem (a ++ b)
  rw [len] at mem
  refine List.mem_flatMap.mpr ⟨a ++ b,List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr (cnt false)⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨a.length,List.mem_range.mpr ?_,?_⟩
  · rw [←len,List.length_append]; omega
  · refine List.mem_map.mpr ⟨parity w,by cases parity w <;> simp,?_⟩
    simp [row,a,b]

def shapes := (0,1,2,0) :: criticalRows

theorem profiles_complete (P : Rules) : profile P ∈
    profiles ((P 0).count 0) ((P 0).count 1) ((P 1).count 0) ((P 1).count 1) :=
  List.mem_flatMap.mpr ⟨_,rows_complete (P 0),List.mem_map.mpr ⟨_,rows_complete (P 1),rfl⟩⟩

theorem cardinalities :
    (criticalRows.map fun (i,j,k,l) => (profiles i j k l).length).sum = 388 ∧
    (profiles 0 1 2 0).length = 24 := by decide +kernel

end ClockSpectra.Profile
