import MSSC.OrbitPools
import MSSC.OrbitHeads
import MSSC.OrbitWeight
import MSSC.OrbitList

/-! Adding the head counts over all pools counts each initial position
at most once per address. The same suffix list is used in every pool. -/
namespace MSSC.RAM.Flow.OrbitK
open Covering GridK MosaicK DonorK

variable {n : Nat} (cap : Nat) (F : Fin n → Bool) (D : MapSpec n) (J : Index n)
    (xs : List (Index n)) (ok : Index n → Bool)

theorem gathered :
    ((pools cap xs).map fun pool => (heads F D J pool ok).length).sum ≤
      2^D.bits * xs.length := by
  have bound (ps : List (List (Index n))) :
      (ps.map fun pool => (heads F D J pool ok).length).sum ≤ 2^D.bits * ps.flatten.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,Nat.mul_add]
      exact Nat.add_le_add (heads_length F D J p ok) ih
  simpa only [pools_flatten] using bound (pools cap xs)

theorem weight_complement : wt (fun j => !F j) = n-wt F := by
  have eq (is : List (Fin n)) : is.countP (fun j => !F j)+is.countP F = is.length := by
    induction is with
    | nil => rfl
    | cons j is ih =>
      rw [List.countP_cons,List.countP_cons,List.length_cons]
      cases F j <;> simp <;> omega
  have total := eq (List.finRange n)
  rw [List.length_finRange] at total
  unfold wt
  omega

variable (tails : List (Index n))

theorem tails_length (nd : tails.Nodup) (inner : ∀ E ∈ tails, innerMask F E = E) :
    tails.length ≤ 2^(n-wt F) := by
  rw [←weight_complement F,←reps_length]
  apply nd.length_le_of_subset
  intro E hE
  apply (mem_reps _ E).mpr
  intro j hj
  have eq := innerMask_bit F E j
  rw [inner E hE,hj,Bool.and_true] at eq
  exact eq.symm

theorem gathered_fixed :
    ((pools cap xs).map fun pool => (heads F D J pool ok).length * tails.length).sum ≤
      2^D.bits * xs.length * tails.length := by
  have scale (ps : List (List (Index n))) :
      (ps.map fun pool => (heads F D J pool ok).length * tails.length).sum =
        (ps.map fun pool => (heads F D J pool ok).length).sum * tails.length := by
    induction ps with
    | nil => simp
    | cons p ps ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Nat.add_mul]
  rw [scale]
  exact Nat.mul_le_mul_right _ (gathered cap F D J xs ok)

theorem gathered_mul (small : tails.length ≤ 2^(n-wt F)) :
    ((pools cap xs).map fun pool => (heads F D J pool ok).length * tails.length).sum ≤
      2^D.bits * xs.length * 2^(n-wt F) :=
  Nat.le_trans (gathered_fixed cap F D J xs ok tails) (Nat.mul_le_mul_left _ small)

theorem gathered_tails (nd : tails.Nodup) (inner : ∀ E ∈ tails, innerMask F E = E) :
    ((pools cap xs).map fun pool => (heads F D J pool ok).length * tails.length).sum ≤
      2^D.bits * xs.length * 2^(n-wt F) :=
  gathered_mul cap F D J xs ok tails (tails_length F tails nd inner)

end MSSC.RAM.Flow.OrbitK
