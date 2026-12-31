import MSSC.PackTapeLink

/-! Compile one entire refinement pass on a true scaled tape,
assuming only a uniform program on the sorted layers. -/
namespace MSSC.Edition2.Evidence
open RAM RAM.Flow
variable {g start : Nat} {reserve duration : Nat → Nat}

def passTime (duration : Nat → Nat) (x : Tape g) := 2^x.n + 2*duration x.n

theorem Bank.pass (bank : Bank start reserve duration) (r : ReadSize reserve)
    (ge : 5 ≤ g) (sufficient : start ≤ g) :
    ∃ result, Write (Tape.scope g (endAt reserve)) result (passTime duration) ∧
      ∀ x : Tape g, x.Finished (result x) 2 := by
  have cap (x : Tape g) : x.base 0 ≤ endAt reserve x :=
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  have live := ready_live ge
  have enough (x : Tape g) : start ≤ x.n := Nat.le_trans sufficient x.large
  have pos (x : Tape g) : 0 < x.n := Nat.lt_of_lt_of_le (by omega) x.large
  have execute := bank.tables (q:=id) (S:=ready g) (dest:=startAt reserve)
    (H:=endAt reserve) live enough pos (live.base 0) (read_start live r)
    reg_room clear_below (fun _ => Nat.le_refl _) tasks (fun _ => Nat.le_refl _)
  obtain ⟨d,compute,kept,tables⟩ := execute
  have frame (x : Tape g) (j : Nat) (lo : 80 ≤ j) (hi : j < x.base 0) : d x j = x.data j :=
    (kept x j hi).trans (clear_above x j lo)
  obtain ⟨out,last,done⟩ := Tape.finish ge cap frame (tables.reader r)
  have init : Write (Tape.scope g (endAt reserve)) cleared (passTime duration) :=
    (clear_write cap).reprice (Poly.const _ 80) fun _ => by omega
  have fin : Write ((Tape.scope g (endAt reserve)).update d) out (passTime duration) :=
    last.mono fun _ => Nat.le_add_right ..
  exact ⟨out,(init.comp compute).comp fin,done⟩

end MSSC.Edition2.Evidence
#print axioms MSSC.Edition2.Evidence.Bank.pass
