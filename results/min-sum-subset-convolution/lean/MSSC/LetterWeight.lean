import MSSC.ChooseLabels
import MSSC.OrbitWeight

/-! Enumerate the letters of a fixed weight on the permitted slots.
The quota enumeration visits exactly the corresponding binomial layer. -/
namespace MSSC.RAM.Flow.LetterK
open Covering

variable {s : Nat} (q : Nat) (S : Fin s → Bool)

def slice : List (Index s) :=
  Quota.patterns [⟨(List.finRange s).filter S,q⟩]

private theorem slots_nodup :
    (Quota.coordinates [⟨(List.finRange s).filter S,q⟩]).Nodup := by
  simpa only [Quota.coordinates,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
    (List.filter_sublist (p:=S)).nodup (List.nodup_finRange s)

theorem slice_nodup : (slice q S).Nodup := by
  have nd := Quota.sumProducts_nodup (slots_nodup q S)
  rw [←Quota.patterns_values (slots_nodup q S),List.nodup_iff_pairwise_ne,List.pairwise_map] at nd
  exact nd.imp fun ne eq => ne (congrArg Fin.val eq)

theorem slice_length : (slice q S).length = Quota.ways (OrbitK.wt S) q := by
  rw [slice,Quota.patterns,List.length_map,Quota.sumProducts_length]
  simp [Quota.Part.piece,Quota.Piece.count,Quota.weights,OrbitK.wt,List.countP_eq_length_filter]

theorem slice_all (s : Nat) :
    (slice q (fun _ : Fin s => true)).length = Quota.ways s q := by
  rw [slice_length]
  rw [OrbitK.wt,List.countP_eq_length_filter,List.filter_eq_self.mpr (fun _ _ => rfl),
    List.length_finRange]

theorem mem_slice (E : Index s) :
    E ∈ slice q S ↔
      (∀ j, bitsOf E j = true → S j = true) ∧ OrbitK.wt (bitsOf E) = q := by
  have weight (sub : ∀ j, bitsOf E j = true → S j = true) :
      ((List.finRange s).filter S).countP (bitsOf E) = OrbitK.wt (bitsOf E) := by
    rw [List.countP_filter]
    apply List.countP_congr
    intro j _
    rw [Bool.and_eq_true]
    exact ⟨And.left,fun h => ⟨h,sub j h⟩⟩
  rw [slice,Quota.mem_patterns (slots_nodup q S),Quota.Realizes]
  simp only [Quota.coordinates,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.mem_filter,List.mem_finRange,true_and,List.forall_mem_singleton]
  exact ⟨fun ⟨h,e⟩ => ⟨h,(weight h).symm.trans e⟩,fun ⟨h,e⟩ => ⟨h,(weight h).trans e⟩⟩

end MSSC.RAM.Flow.LetterK
