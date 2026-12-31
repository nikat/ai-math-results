import MSSC.PackEvidenceLookup

/-! Read a flag by taking the OR of six tests. No uniqueness
assumption is needed for ties between profiles or permutations. -/
namespace MSSC.Edition2.Evidence
open RAM RAM.Flow Covering

variable {g : Nat} {I : Type} {S : Scope I} {q : I → Tape g}
    {reserve : Nat → Nat} {out : Tape g → Mem}

open Classical in
private theorem union_read {A : Type} (xs : List A) (P : I → A → Prop)
    (get : ∀ a ∈ xs, ∃ v, Read S v ∧ ∀ i, 0 < v i ↔ P i a) :
    Read S fun i => if ∃ a ∈ xs, P i a then 1 else 0 := by
  induction xs with
  | nil => simpa only [List.not_mem_nil,false_and,exists_false,ite_false] using Read.literal S 0
  | cons a xs ih =>
    obtain ⟨v,read,test⟩ := get a List.mem_cons_self
    have tail := ih fun b hb => get b (List.mem_cons_of_mem _ hb)
    apply (read.ifPos (Read.literal S 1) tail).congr
    intro i
    by_cases y : 0 < v i
    · exact (ite_eq_left y).trans (ite_eq_left (show ∃ b ∈ a::xs, P i b from
        ⟨a,List.mem_cons_self,(test i).mp y⟩)).symm
    · rw [ite_eq_right y]
      apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
      apply propext
      constructor
      · rintro ⟨b,mem,p⟩
        exact ⟨b,List.mem_cons_of_mem _ mem,p⟩
      · rintro ⟨b,mem,p⟩
        rcases List.mem_cons.mp mem with rfl|h
        · exact False.elim (y ((test i).mpr p))
        · exact ⟨b,h,p⟩

theorem Tables.reader
    (tables : Tables id Tape.size (startAt (g:=g) reserve) out tasks)
    (r : ReadSize reserve) : Tape.FlagReader (endAt reserve) out := by
  classical
  intro b hb J D p live high same z idx
  let P := fun i rho => Found (p i) rho (slot rho (z i)).val (payload (p i) rho b)
  have access := union_read (S:=D) orders P fun rho hr =>
    tables.lookup r live high same (task_mem b hb rho hr) (z:=z) idx
  apply access.congr
  intro i
  unfold Tape.flag
  exact ite_congr (propext (found_tag (p i) b (z i))) (fun _ => rfl) (fun _ => rfl)

end MSSC.Edition2.Evidence
