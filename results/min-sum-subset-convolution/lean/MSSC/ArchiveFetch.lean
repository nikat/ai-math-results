import MSSC.ArchiveIndex

/-! The index points to the first pair, including when the tape is empty. -/
namespace MSSC.RAM.Flow.ArchiveK
open SweepK MountK

variable {rs : List Patch} {a b x j i J : Nat} {r : Patch} {v : Mem}

private theorem access (index : QuotaK.Tape v b (pointers a rs))
    (contents : QuotaK.Tape v a (body rs)) (lookup : rs[j]? = some r) :
    ∃ t : Nat, v (b+j) = t ∧ v (t-1) = r.length ∧
      a < t ∧ t+2*r.length ≤ a+(body rs).length ∧ QuotaK.Tape v t (pairs r) := by
  induction rs generalizing a b j with
  | nil => simp at lookup
  | cons y ys ih =>
    rw [pointers,QuotaK.Tape] at index
    rw [body,List.flatMap_cons,←body,List.cons_append,QuotaK.Tape,
      ShiftK.tape_append_iff,pairs_length] at contents
    rw [body,List.flatMap_cons,←body,List.length_append,List.length_cons,pairs_length]
    cases j with
    | zero =>
      simp at lookup
      subst y
      exact ⟨a+1,index.1,contents.1,by omega,by omega,contents.2.1⟩
    | succ j =>
      obtain ⟨t,ptr,num,lo,hi,tape⟩ := ih index.2 contents.2.2 (j:=j) lookup
      rw [show b+(j+1) = b+1+j by omega]
      exact ⟨t,ptr,num,by omega,by omega,tape⟩

theorem fetch (tape : QuotaK.Tape v b (file b rs)) (lookup : rs[j]? = some r) :
    ∃ t : Nat, v (b+j) = t ∧ v (t-1) = r.length ∧
      b+j < t-1 ∧ b ≤ t ∧ t+2*r.length ≤ b+(file b rs).length ∧ QuotaK.Tape v t (pairs r) := by
  rw [file,ShiftK.tape_append_iff,pointers_length] at tape
  obtain ⟨t,ptr,num,lo,hi,payload⟩ := access tape.1 tape.2 lookup
  have hj : j < rs.length := (List.getElem?_eq_some_iff.mp lookup).choose
  rw [file,List.length_append,pointers_length]
  exact ⟨t,ptr,num,by omega,by omega,by omega,payload⟩

end MSSC.RAM.Flow.ArchiveK
