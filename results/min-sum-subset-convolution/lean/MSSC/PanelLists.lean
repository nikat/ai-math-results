import MSSC.LetterFrame

/-! Build the ordinary suffix and all local weight slices as a single
product of quota lists. The layout permutation ensures that the free
coordinates are covered without overlaps. -/
namespace MSSC.RAM.Flow.PanelK
open Covering GridK DonorK MosaicK

variable {n m s d w : Nat} (F : Fin n → Bool) (slot : Fin m → Fin s → Fin n)
    (loc : Fin d → Fin w → Option (Fin n)) (A x : Nat)

def slices : List (Quota.Part n) :=
  ⟨coords loc,A⟩ :: (List.finRange m).map fun j => ⟨(List.finRange s).map (slot j),x⟩

def inner := Quota.patterns (slices slot loc A x)

theorem coords_slices :
    Quota.coordinates (slices slot loc A x) =
      coords loc ++ (List.finRange m).flatMap fun j => (List.finRange s).map (slot j) := by
  rw [slices,Quota.coordinates,List.flatMap_cons,List.flatMap_map]

structure Layout : Prop where
  perm : (coords loc ++ (List.finRange m).flatMap fun j =>
    (List.finRange s).map (slot j)).Perm ((List.finRange n).filter fun j => !F j)

theorem slices_nodup (h : Layout F slot loc) :
    (Quota.coordinates (slices slot loc A x)).Nodup := by
  rw [coords_slices]
  exact h.perm.symm.nodup (List.filter_sublist.nodup (List.nodup_finRange n))

theorem inner_nodup (h : Layout F slot loc) : (inner slot loc A x).Nodup := by
  have nd := slices_nodup F slot loc A x h
  have distinct := Quota.sumProducts_nodup nd
  rw [←Quota.patterns_values nd,List.nodup_iff_pairwise_ne,List.pairwise_map] at distinct
  exact distinct.imp fun ne eq => ne (congrArg Fin.val eq)

private theorem supported (h : Layout F slot loc) (E : Index n) :
    (∀ j, bitsOf E j = true → j ∈ Quota.coordinates (slices slot loc A x)) ↔
      innerMask F E = E := by
  have free (j : Fin n) : j ∈ Quota.coordinates (slices slot loc A x) ↔ F j = false := by
    rw [coords_slices,h.perm.mem_iff]
    simp
  simp only [free]
  constructor
  · intro sub
    apply index_ext
    intro j
    change bitsOf (innerMask F E) j = bitsOf E j
    rw [innerMask_bit]
    cases hj : bitsOf E j
    · simp
    · rw [sub j hj]; rfl
  · intro eq j hj
    have bit := innerMask_bit F E j
    rw [eq,hj] at bit
    cases e : F j <;> simp [e] at bit ⊢

theorem inner_mem (h : Layout F slot loc) (E : Index n) :
    E ∈ inner slot loc A x ↔ innerMask F E = E ∧
      Kron.suffixWeight (pack loc E) = A ∧ ∀ j, population slot j E = x := by
  rw [inner,Quota.mem_patterns (slices_nodup F slot loc A x h),Quota.Realizes,
    supported F slot loc A x h,pack_weight]
  simp only [slices,List.forall_mem_cons,List.forall_mem_map,List.mem_finRange,forall_const,
    List.countP_map,population,Function.comp_def]

private theorem local_volume (js : List (Fin m)) :
    Quota.volume ((js.map (fun j => (⟨(List.finRange s).map (slot j),x⟩ : Quota.Part n))).map
      Quota.Part.piece) = (Quota.ways s x)^js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,List.map_cons,Quota.volume_cons,ih,List.length_cons,Nat.pow_succ,
      Nat.mul_comm]
    simp only [Quota.Part.piece,Quota.Piece.count,Quota.weights,List.length_map,
      List.length_finRange]

theorem inner_length :
    (inner slot loc A x).length = Quota.ways (coords loc).length A * (Quota.ways s x)^m := by
  rw [inner,Quota.patterns,List.length_map,Quota.sumProducts_length,slices,List.map_cons,
    Quota.volume_cons,local_volume,List.length_finRange]
  simp only [Quota.Part.piece,Quota.Piece.count,Quota.weights,List.length_map]

end MSSC.RAM.Flow.PanelK
