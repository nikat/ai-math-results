import MSSC.TierLists
import MSSC.TierValid

/-! The first operand automatically satisfies its prescribed slice
weights, both for placed cuts and for pairs reconstructed from the
two independent layers. Each check uses a target slice. -/
namespace MSSC.Covering.Tier
open Mixed Quota Join

variable {n : Nat} {p : List Nat} {is : List (Fin n)} {B : Shape}
  {c : Cut n} {checks : List (Part n)} {T J : Index n} (r : Roles)

theorem arranged_first (h : Arranged B (is.map (encode c))) :
    Layer (parts (first r) is B) (roleCut r c).2 := by
  induction B generalizing is with
  | nil => simp [Layer,parts]
  | cons q B ih =>
    rw [arranged_cons,←List.map_take,←List.map_drop] at h
    rw [parts,layer_cons]
    refine ⟨?_,ih h.2⟩
    rw [←first_count r]
    exact (h.1.map r.tof).count_eq 0

theorem split_first (hp : (List.range n).Perm p) (len : B.flatten.length = n)
    (hc : c ∈ splitCuts n B p) : Layer (slices (first r) n B p) (roleCut r c).2 := by
  have h := ((mem_splitCuts hp len).mp hc).2
  rw [read_positions hp] at h
  exact arranged_first r h

theorem split_checks (hp : (List.range n).Perm p) (len : B.flatten.length = n)
    (sub : ∀ q ∈ checks, q ∈ slices (first r) n B p) :
    ∀ c ∈ splitCuts n B p, Layer checks (roleCut r c).2 :=
  fun _ hc q hq => split_first r hp len hc q (sub q hq)

theorem shared (sub : ∀ q ∈ checks, q ∈ slices (first r) n B p) :
    ∀ q ∈ checks, ∃ t ∈ slices (target r) n B p, q.positions = t.positions := by
  intro q hq
  obtain ⟨t,ht,eq⟩ := parts_match (first r) (target r) (sub q hq)
  exact ⟨t,ht,eq.symm⟩

theorem parts_other (h : Valid T J) (ht : Layer (parts (target r) is B) T)
    (hj : Layer (parts (second r) is B) J) : Layer (parts (first r) is B) (other T J) := by
  induction B generalizing is with
  | nil => simp [Layer,parts]
  | cons q B ih =>
    rw [parts,layer_cons] at ht hj ⊢
    refine ⟨?_,ih ht.2 hj.2⟩
    have eq := split_count h (is.take q.length)
    rw [hj.1,ht.1,target,Nat.add_comm (first r q)] at eq
    exact Nat.add_left_cancel eq

theorem other_first (h : Valid T J) (ht : Layer (slices (target r) n B p) T)
    (hj : Layer (slices (second r) n B p) J) : Layer (slices (first r) n B p) (other T J) :=
  parts_other r h ht hj

theorem other_checks (sub : ∀ q ∈ checks, q ∈ slices (first r) n B p)
    (h : Valid T J) (ht : Layer (slices (target r) n B p) T)
    (hj : Layer (slices (second r) n B p) J) : Layer checks (other T J) :=
  fun q hq => other_first r h ht hj q (sub q hq)

theorem other_checks_of_mem (hp : (List.range n).Perm p) (len : B.flatten.length = n)
    (sub : ∀ q ∈ checks, q ∈ slices (first r) n B p) (h : Valid T J)
    (ht : T ∈ targets r n B p) (hj : J ∈ seconds r n B p) :
    Layer checks (other T J) :=
  other_checks r sub h ((mem_allowed _ hp len _).mp ht) ((mem_allowed _ hp len _).mp hj)

end MSSC.Covering.Tier
