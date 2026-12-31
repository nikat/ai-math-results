import MSSC.LetterWeight
import MSSC.OrbitList

/-! Each output letter records one split, a right mask of prescribed
weight on its field, and a pivot supported outside that right mask. -/
namespace MSSC.RAM.Flow.LetterK
open Covering

variable {s r : Nat} (field : Fin r → Fin s → Bool) (q : Nat)

def choices : List (Fin r × Index s × Index s) :=
  (List.finRange r).flatMap fun i =>
    (slice q (field i)).flatMap fun J =>
      (OrbitK.reps (fun k => field i k && !bitsOf J k)).map fun P => (i,J,P)

theorem mem_choices (i : Fin r) (J P : Index s) :
    (i,J,P) ∈ choices field q ↔
      (∀ k, bitsOf J k = true → field i k = true) ∧ OrbitK.wt (bitsOf J) = q ∧
      (∀ k, bitsOf P k = true → field i k = true ∧ bitsOf J k = false) := by
  simp [choices,mem_slice,OrbitK.mem_reps,and_assoc]
  constructor
  · rintro ⟨_,_,sub,weight,_,pivot,rfl,rfl,rfl⟩
    exact ⟨sub,weight,pivot⟩
  · rintro ⟨sub,weight,pivot⟩
    exact ⟨i,J,sub,weight,P,pivot,rfl,rfl,rfl⟩

theorem choices_nodup : (choices field q).Nodup := by
  rw [choices,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_flatMap]
    constructor
    · intro J _
      rw [List.pairwise_map]
      exact (OrbitK.reps_nodup _).imp fun ne eq => ne (congrArg (fun x => x.2.2) eq)
    · apply (slice_nodup q (field i)).imp
      intro J K ne x hx y hy eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg (fun x => x.2.1) eq)
  · apply (List.nodup_finRange r).imp
    intro i j ne x hx y hy eq
    obtain ⟨_,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq)

private theorem weight_diff (S : Fin s → Bool) (J : Index s)
    (sub : ∀ k, bitsOf J k = true → S k = true) :
    OrbitK.wt (fun k => S k && !bitsOf J k) = OrbitK.wt S - OrbitK.wt (bitsOf J) := by
  have bits : bitsOf (mask S) = S := funext (mask_bit _)
  have valid := (Join.valid_bits (mask S) J).mpr (by rwa [bits])
  have rest : bitsOf (other (mask S) J) = (fun k => S k && !bitsOf J k) := by
    funext k
    rw [Join.other_bit valid,bits]
  have eq := Tier.split_count valid (List.finRange s)
  rw [bits,rest] at eq
  unfold OrbitK.wt
  omega

theorem choices_length (h : Nat) (uniform : ∀ i, OrbitK.wt (field i) = h) :
    (choices field q).length = r * (Quota.ways h q * 2^(h-q)) := by
  rw [choices,List.length_flatMap]
  have size (i : Fin r) :
      ((slice q (field i)).flatMap fun J =>
        (OrbitK.reps (fun k => field i k && !bitsOf J k)).map fun P => (i,J,P)).length =
        Quota.ways h q * 2^(h-q) := by
    rw [List.length_flatMap,List.map_congr_left (g:=fun _ => 2^(h-q)) ?_,
      List.map_const',List.sum_replicate_nat,slice_length,uniform]
    intro J hJ
    obtain ⟨sub,weight⟩ := (mem_slice q (field i) J).mp hJ
    rw [List.length_map,OrbitK.reps_length,weight_diff (field i) J sub,weight,uniform]
  rw [List.map_congr_left (g:=fun _ => Quota.ways h q * 2^(h-q)) (fun i _ => size i),
    List.map_const',List.sum_replicate_nat,List.length_finRange]

end MSSC.RAM.Flow.LetterK
