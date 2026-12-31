import MSSC.PanelLists

/-! The ordinary suffix and the local blocks together occupy every
coordinate outside the outer field exactly once. -/
namespace MSSC.RAM.Flow.PanelK
open Covering GridK DonorK

variable {n m s d w : Nat} {F : Fin n → Bool} {slot : Fin m → Fin s → Fin n}
    {loc : Fin d → Fin w → Option (Fin n)} (h : Layout F slot loc)

include h

theorem Layout.free (j : Fin n) :
    F j = false ↔ (∃ a k, loc a k = some j) ∨ (∃ i a, slot i a = j) := by
  have eq := (h.perm.mem_iff (a:=j)).symm
  simpa only [List.mem_append,mem_coords,List.mem_flatMap,List.mem_map,List.mem_filter,
    List.mem_finRange,true_and,Bool.not_eq_true'] using eq

theorem Layout.off (a : Fin d) (k : Fin w) (j : Fin n) (mem : loc a k = some j) :
    F j = false :=
  (h.free j).mpr (.inl ⟨a,k,mem⟩)

theorem Layout.localOff (j : Fin m) (k : Fin s) : F (slot j k) = false :=
  (h.free _).mpr (.inr ⟨j,k,rfl⟩)

theorem Layout.cover (j : Fin n) :
    F j = true ∨ (∃ a k, loc a k = some j) ∨ (∃ i a, slot i a = j) := by
  rw [←h.free]
  cases F j <;> simp

theorem Layout.length : (coords loc).length + m*s = n-OrbitK.wt F := by
  rw [←OrbitK.weight_complement,OrbitK.wt,List.countP_eq_length_filter,←h.perm.length_eq]
  simp only [List.length_append,List.length_flatMap,List.length_map,List.length_finRange,
    List.map_const',List.sum_replicate_nat]

theorem Layout.inner_pack (E : Index n) : pack loc (innerMask F E) = pack loc E :=
  (MosaicK.pack_outside F loc h.off (outerMask F E) (innerMask F E)).symm.trans
    (congrArg (pack loc) (MosaicK.splice F E))

theorem Layout.weight (E : Index n) :
    Kron.suffixWeight (pack loc (innerMask F E)) = Kron.suffixWeight (pack loc E) :=
  congrArg Kron.suffixWeight (h.inner_pack E)

theorem Layout.population (j : Fin m) (E : Index n) :
    MosaicK.population slot j (innerMask F E) = MosaicK.population slot j E := by
  apply List.countP_congr
  intro k _
  simp [innerMask_bit,h.localOff]

end MSSC.RAM.Flow.PanelK
