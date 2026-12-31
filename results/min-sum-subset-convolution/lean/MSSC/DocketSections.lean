import MSSC.DocketBind

/-! Each prefix contributes one shared list followed by the request
and head data of its own groups. A common directory follows all lists. -/
namespace MSSC.RAM.Flow.DocketK
open Covering Covering.Bundle Kron FuseK DonorK GridK MosaicK

variable {n u v b c s r K J w digit : Nat}
    (Z : Engine u v b c s r K J w digit) (dest : Part n → Nat) (i : Nat)
    (t z : Nat)


abbrev Section (n u v b c s w K : Nat) :=
  List Nat × List (Batch n u v b c s w K)

def segment (g : Section n u v b c s w K) := g.1 ++ payload Z dest i g.2

def arrange : Nat → List (Section n u v b c s w K) → List (Batch n u v b c s w K)
  | _, [] => []
  | a, g :: gs =>
    assign Z dest i a z (a+g.1.length) g.2 ++ arrange (a+(segment Z dest i g).length) gs

variable (a : Nat) (gs : List (Section n u v b c s w K))

def streams := gs.flatMap (segment Z dest i)

theorem arrange_length :
    (arrange Z dest i z a gs).length = (gs.flatMap Prod.snd).length := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih =>
    rw [arrange,List.length_append,assign_length,ih,List.flatMap_cons,List.length_append]

theorem arrange_flat {α : Type} (f : Batch n u v b c s w K → List α)
    (stable : ∀ P k l, f (move P k l z) = f P) :
    (arrange Z dest i z a gs).flatMap f = (gs.flatMap Prod.snd).flatMap f := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih =>
    rw [arrange,List.flatMap_append,assign_flat _ _ _ _ _ _ _ f (fun P k => stable P k a),
      ih,List.flatMap_cons,List.flatMap_append]

theorem arrange_charge (j β E : Nat) :
    ((arrange Z dest i z a gs).map fun P => P.charge Z j n β E).sum =
      ((gs.flatMap Prod.snd).map fun P => P.charge Z j n β E).sum := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih =>
    rw [arrange,List.map_append,List.sum_append,assign_charge,ih,List.flatMap_cons,
      List.map_append,List.sum_append]


theorem locate_pair {st : Mem}
    (eq : ∀ g ∈ gs, ∀ P ∈ g.2, shared P Z = g.1)
    (tape : QuotaK.Tape st a (streams Z dest i gs))
    {A : Batch n u v b c s w K} (mem : A ∈ arrange Z dest i z a gs) :
    ∃ P ∈ gs.flatMap Prod.snd, ∃ o k, A = move P k o z ∧ a ≤ o ∧
      o+(shared P Z).length ≤ k ∧
      k+(varying P Z dest i).length ≤ a+(streams Z dest i gs).length ∧
      QuotaK.Tape st o (shared P Z) ∧ QuotaK.Tape st k (varying P Z dest i) := by
  induction gs generalizing a with
  | nil => simp [arrange] at mem
  | cons g gs ih =>
    rw [arrange,List.mem_append] at mem
    rw [streams,List.flatMap_cons,ShiftK.tape_append_iff] at tape
    rw [List.flatMap_cons,streams,List.flatMap_cons,List.length_append]
    rcases mem with first | more
    · have h := tape.1
      rw [segment,ShiftK.tape_append_iff] at h
      obtain ⟨P,hp,k,he,lo,hi,rd⟩ := locate Z dest i a z _ _ h.2 first
      refine ⟨P,List.mem_append_left _ hp,a,k,he,Nat.le_refl _,?_,?_,?_,rd⟩
      · rw [eq g List.mem_cons_self P hp]; exact lo
      · rw [segment,List.length_append]; omega
      · rw [eq g List.mem_cons_self P hp]; exact h.1
    · obtain ⟨P,hp,o,k,he,lo,mid,hi,rd,rd'⟩ :=
        ih _ (fun e hg => eq e (List.mem_cons_of_mem g hg)) tape.2 more
      unfold streams at hi
      exact ⟨P,List.mem_append_right _ hp,o,k,he,by omega,mid,by omega,rd,rd'⟩

end MSSC.RAM.Flow.DocketK
