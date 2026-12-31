import MSSC.DocketFiled

/-! Assign consecutive addresses to the variable streams. A suffix of
the relocated list determines its header index in the reverse directory. -/
namespace MSSC.RAM.Flow.DocketK
open Covering Covering.Bundle Kron FuseK DonorK GridK MosaicK

variable {n u v b c s r K J w digit : Nat}
    (Z : Engine u v b c s r K J w digit) (dest : Part n → Nat) (i : Nat)
    (t z : Nat)


def assign : Nat → List (Batch n u v b c s w K) → List (Batch n u v b c s w K)
  | _,[] => []
  | a,P::ps => move P a t z :: assign (a+(varying P Z dest i).length) ps

variable (a : Nat) (ps : List (Batch n u v b c s w K))

theorem assign_length : (assign Z dest i t z a ps).length = ps.length := by
  induction ps generalizing a with
  | nil => rfl
  | cons P ps ih => rw [assign,List.length_cons,List.length_cons,ih]

theorem assign_flat {α : Type} (f : (Batch n u v b c s w K) → List α)
    (stable : ∀ P k, f (move P k t z) = f P) :
    (assign Z dest i t z a ps).flatMap f = ps.flatMap f := by
  induction ps generalizing a with
  | nil => rfl
  | cons P ps ih => rw [assign,List.flatMap_cons,List.flatMap_cons,stable,ih]

theorem assign_charge (j β E : Nat) :
    ((assign Z dest i t z a ps).map fun P => P.charge Z j n β E).sum =
      (ps.map fun P => P.charge Z j n β E).sum := by
  induction ps generalizing a with
  | nil => rfl
  | cons P ps ih =>
    rw [assign,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,charge_move,ih]

def payload := ps.flatMap fun P => varying P Z dest i

theorem locate {st : Mem} (tape : QuotaK.Tape st a (payload Z dest i ps))
    {A : (Batch n u v b c s w K)} (mem : A ∈ assign Z dest i t z a ps) :
    ∃ P ∈ ps, ∃ k, A = move P k t z ∧ a ≤ k ∧
      k+(varying P Z dest i).length ≤ a+(payload Z dest i ps).length ∧
      QuotaK.Tape st k (varying P Z dest i) := by
  induction ps generalizing a with
  | nil => simp [assign] at mem
  | cons P ps ih =>
    rw [assign,List.mem_cons] at mem
    rw [payload,List.flatMap_cons,ShiftK.tape_append_iff] at tape
    rw [payload,List.flatMap_cons,List.length_append]
    rcases mem with eq | next
    · exact ⟨P,List.mem_cons_self,a,eq,Nat.le_refl _,Nat.add_le_add_left
        (Nat.le_add_right ..) _,tape.1⟩
    · obtain ⟨Q,hm,k,eq,lo,hi,read⟩ := ih _ tape.2 next
      unfold payload at hi
      exact ⟨Q,List.mem_cons_of_mem P hm,k,eq,by omega,by omega,read⟩

def book := directory (assign Z dest i t z a ps) DocketK.header

theorem book_length :
    (book Z dest i t z a ps).length = 13*(ps.length+1) := by
  rw [book,directory_length _ _ (fun _ _ => rfl),assign_length]

end MSSC.RAM.Flow.DocketK
