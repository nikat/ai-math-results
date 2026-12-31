import MSSC.PanelFamily

/-! Input sizes for a single shared group. The complete left record
is uniquely determined by its address and the reconstructed mask. -/
namespace MSSC.RAM.Flow.PanelK.Design
open Covering Covering.Bundle DonorK MosaicK LetterK

variable {n m s r d w i t : Nat} {L : Spec s r} {p : Part n}

theorem small (U : Design n m d w L) (hn : 0 < n) (hs : 2 ≤ s) : m < n := by
  have span := U.layout.length
  have twice := Nat.mul_le_mul_left m hs
  omega

theorem parts_left (P : Parts n t) :
    P.heads.length * P.tails.length ≤ 2^(n+t) := by
  have sub : P.left ⊆ ((addresses t).flatMap fun a =>
      (List.finRange (2^n)).map (Prod.mk a)) :=
    fun x _ => List.mem_flatMap.mpr ⟨x.1,all_addresses _,
      List.mem_map.mpr ⟨x.2,List.mem_finRange _,rfl⟩⟩
  have len := P.left_nodup.length_le_of_subset sub
  simp only [Parts.left,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate_nat,addresses_length,List.length_finRange] at len
  rw [Nat.pow_add,Nat.mul_comm (2^n)]
  exact len

theorem parts_right (P : Parts n t) : P.right.length ≤ 2^n := by
  have sub : P.right ⊆ List.finRange (2^n) := fun x _ => List.mem_finRange x
  simpa only [List.length_finRange] using P.rn.length_le_of_subset sub

variable {U : Design n m d w L} (S : U.Split p i)
    (g : List (Index n)) (hg : g ∈ U.groups p i)

theorem Split.left_length :
    (S.frame g hg).input.parts.heads.length * (S.frame g hg).input.parts.tails.length ≤
      2^(n+(p.stage i).D.bits) :=
  parts_left (S.frame g hg).input.parts

theorem Split.right_length :
    (S.frame g hg).input.parts.right.length ≤ 2^(n+(p.stage i).D.bits) :=
  Nat.le_trans (parts_right (S.frame g hg).input.parts)
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))

end MSSC.RAM.Flow.PanelK.Design
