import MSSC.LetterTensor
import MSSC.OrbitGather

/-! Once the output letter is known, only the suffix of the right input
can vary. Enumerate that suffix in a single binomial layer. -/
namespace MSSC.RAM.Flow.LetterK.Spec
open Covering OrbitK Kron

variable {s r : Nat} (L : Spec s r) (z : Fin (L.R*L.zs.length))

private theorem bits_mask (f : Fin s → Bool) : bitsOf (mask f) = f :=
  funext (mask_bit _)

private theorem output_field :
    wt (L.out z).field = L.h ∧ wt (L.out z).J = L.q ∧
    ∀ j, (L.out z).J j = true → (L.out z).field j = true := by
  let c := L.zs[rightFin z]
  have mem : (c.1,c.2.1,c.2.2) ∈ choices L.field L.q :=
    List.get_mem L.zs (rightFin z)
  obtain ⟨sub,weight,_⟩ := (mem_choices _ _ _ _ _).mp mem
  exact ⟨L.uniform c.1,weight,sub⟩

def rightSlice : List (Index s) :=
  (slice (L.y-L.q) (fun j => !(L.out z).field j)).map
    (fun U => mask fun j => (L.out z).J j || bitsOf U j)

theorem rightSlice_length :
    (L.rightSlice z).length = Quota.ways (s-L.h) (L.y-L.q) := by
  rw [rightSlice,List.length_map,slice_length,weight_complement,(L.output_field z).1]

theorem rightSlice_nodup : (L.rightSlice z).Nodup := by
  rw [rightSlice,List.nodup_iff_pairwise_ne,List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (slice_nodup _ _)
  intro U V hu hv ne eq
  have sub := (L.output_field z).2.2
  have fu := ((mem_slice _ _ _).mp hu).1
  have fv := ((mem_slice _ _ _).mp hv).1
  apply ne
  apply index_ext
  intro j
  change bitsOf U j = bitsOf V j
  have e := congrArg (fun M => bitsOf M j) eq
  rw [bits_mask,bits_mask] at e
  cases hj : (L.out z).J j with
  | false => simpa only [hj,Bool.false_or] using e
  | true =>
    have u : bitsOf U j = false :=
      Bool.eq_false_iff.mpr fun h => by simpa [sub j hj] using fu j h
    have v : bitsOf V j = false :=
      Bool.eq_false_iff.mpr fun h => by simpa [sub j hj] using fv j h
    exact u.trans v.symm

theorem rightSlice_support
    (x : Fin (L.R*2^L.t*L.xs.length)) (y : Fin L.ys.length)
    (nonzero : L.T.tensor x y z ≠ 0) : L.ys[y] ∈ L.rightSlice z := by
  obtain ⟨_,weight,sub⟩ := L.output_field z
  have fit : L.T.Fits x y z := Decidable.byContradiction fun h =>
    nonzero ((L.T.tensor_zero x y z).mpr h)
  have agree : ∀ j, (L.out z).field j = true → bitsOf L.ys[y] j = (L.out z).J j :=
    fit.2.2.1
  let J := mask (L.out z).J
  have bits : bitsOf J = (L.out z).J := funext (mask_bit _)
  have valid : Valid L.ys[y] J := by
    apply (Join.valid_bits ..).mpr
    rw [bits]
    intro j hj
    exact (agree j (sub j hj)).trans hj
  rw [rightSlice,List.mem_map]
  refine ⟨other L.ys[y] J,(mem_slice _ _ _).mpr ⟨?_,?_⟩,?_⟩
  · intro j hj
    rw [Join.other_bit valid,bits] at hj
    cases h : (L.out z).field j with
    | false => rfl
    | true =>
      rw [agree j h,Bool.and_not_self] at hj
      contradiction
  · have size : wt (bitsOf L.ys[y]) = L.y :=
      ((mem_slice L.y (fun _ => true) _).mp (List.get_mem L.ys y)).2
    have count := Tier.split_count valid (List.finRange s)
    rw [bits] at count
    unfold wt at weight size ⊢
    omega
  · apply index_ext
    intro j
    change bitsOf (mask _) j = bitsOf L.ys[y] j
    rw [bits_mask,Join.other_bit valid,bits]
    cases h : (L.out z).J j with
    | false => simp
    | true => rw [agree j (sub j h),h]; rfl

end MSSC.RAM.Flow.LetterK.Spec
