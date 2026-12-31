import MSSC.MountStage

/-! A table maps the remaining stage count to a patch tape.
Each tape begins with its logical length followed by address/value pairs. -/
namespace MSSC.RAM.Flow.ArchiveK
open SweepK MountK

abbrev Patch := List (Nat × Nat)

def entries (R : Nat → Patch) (J : Nat) : List Patch :=
  List.ofFn (fun j : Fin J => R (J-1-j.val))

theorem entries_at {J i : Nat} (R : Nat → Patch) (hi : i < J) :
    (entries R J)[J-1-i]? = some (R i) := by
  rw [entries,List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),
    List.getElem_ofFn]
  simp only [show J-1-(J-1-i) = i by omega]

def body (rs : List Patch) := rs.flatMap fun r => r.length :: pairs r

def pointers : Nat → List Patch → List Nat
  | _, [] => []
  | a, r :: rs => (a+1) :: pointers (a+1+2*r.length) rs

def file (b : Nat) (rs : List Patch) := pointers (b+rs.length) rs ++ body rs

variable (rs : List Patch) (b : Nat)

theorem body_length : (body rs).length = rs.length+2*(rs.map List.length).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [body,List.flatMap_cons,←body,List.length_append,List.length_cons,pairs_length,
      ih,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem pointers_length : (pointers b rs).length = rs.length := by
  induction rs generalizing b with
  | nil => rfl
  | cons r rs ih => rw [pointers,List.length_cons,ih,List.length_cons]

theorem file_length : (file b rs).length = 2*(rs.length+(rs.map List.length).sum) := by
  rw [file,List.length_append,pointers_length,body_length]
  omega

end MSSC.RAM.Flow.ArchiveK
