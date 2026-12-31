import MSSC.SpliceLinked

/-! A retry keeps the coordinate layout and replaces only the open
labels. The local split word is retrieved by a numeric field tag,
which is unchanged when some labels are closed. -/
namespace MSSC.RAM.Flow.ReplayK
open Covering Covering.Bundle Mixed Cells SpliceK ArchiveK LetterK MosaicK
open PanelK PanelK.Design

variable {n m s r w K J i quota : Nat} {L : Spec s r} {p q : Part n}
    {D : Design n m (m/K+1) w L} {S : D.Split p i}
    {R : Cut n → Int}

def updateSplit (V : D.Split q i) (t : Trial R) : D.Split (updatedPart t q) i :=
  ⟨V.extend,V.suffix,V.extract,V.split,V.localField,V.action,V.checks,V.second,
    V.observed,V.right,V.target,V.full⟩

theorem common_updated {V : D.Split q i} (h : Common S V) (t : Trial R) :
    Common S (updateSplit V t) :=
  ⟨h.bits,h.extract,h.same⟩

def lookup (Y : Series S quota) (q : Part n) : Fin m → Fin r :=
  let j := (Y.parts.map fieldTag).idxOf (fieldTag q)
  (Y.parts[j]?.map Y.pick).getD S.split

theorem lookup_updated (Y : Series S quota) (t : Trial R)
    (nd : (Y.parts.map fieldTag).Nodup) (hq : q ∈ Y.parts) :
    lookup Y (updatedPart t q) = Y.pick q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hq
  have idx := nd.idxOf_getElem j (by rwa [List.length_map])
  rw [List.getElem_map] at idx
  simp only [lookup,fieldTag_updated,idx,List.getElem?_eq_getElem hj,Option.map_some,
    Option.getD_some]

def updateSeries (Y : Series S quota) (t : Trial R) (nd : (Y.parts.map fieldTag).Nodup) :
    Series S quota where
  parts := Y.parts.map (updatedPart t)
  pick := lookup Y
  shared := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    obtain ⟨V,common,split,perm,eq⟩ := Y.shared a ha
    exact ⟨updateSplit V t,common_updated common t,
      split.trans (lookup_updated Y t nd ha).symm,perm,eq⟩

variable (U : Sheet n i K w L) (t : Trial R)
    (nd : (U.family.parts.map fieldTag).Nodup)

def updateSheet : Sheet n i K w L :=
  { U with family := updateSeries U.family t nd }

theorem parts_updated :
    (updateSheet U t nd).family.parts = U.family.parts.map (updatedPart t) := rfl

theorem pick_updated (hq : q ∈ U.family.parts) :
    (updateSheet U t nd).family.pick (updatedPart t q) = U.family.pick q :=
  lookup_updated U.family t nd hq

theorem tags_updated :
    ((updateSheet U t nd).family.parts.map fieldTag) = U.family.parts.map fieldTag := by
  rw [parts_updated,List.map_map]
  rfl

theorem jobs_updated :
    ((updateSheet U t nd).family.allTasks Series.emptyPorts).length =
      (U.family.allTasks Series.emptyPorts).length := by
  simp only [Series.allTasks,List.length_flatMap,Family.tasks_length]
  rfl

variable {N digit : Nat}
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)

theorem charge_updated (degree β E : Nat) :
    (((updateSheet U t nd).family.allTasks Series.emptyPorts).map fun P =>
      P.charge Z degree n β E) =
    ((U.family.allTasks Series.emptyPorts).map fun P => P.charge Z degree n β E) := by
  simp only [Series.allTasks,List.map_flatMap,Family.tasks,List.map_map]
  rfl

theorem stream_exact :
    (updateSheet U t nd).family.streamSize Z + 4*keyCount U.family.parts =
      U.family.streamSize Z + 4*keyCount (U.family.parts.map (updatedPart t)) := by
  rw [Series.streamSize,Series.streamSize,Series.all_heads,Series.all_heads,parts_updated]
  simp only [updateSheet,keyCount]
  omega

theorem stream_updated :
    (updateSheet U t nd).family.streamSize Z ≤ U.family.streamSize Z := by
  have := stream_exact U t nd Z
  have := keyCount_updated U.family.parts t
  omega

def updateSheets (sheets : (i : Nat) → i < J → Sheet n i K w L) (t : Trial R)
    (sep : ∀ i, ∀ hi : i < J, ((sheets i hi).family.parts.map fieldTag).Nodup) :
    (i : Nat) → i < J → Sheet n i K w L :=
  fun i hi => updateSheet (sheets i hi) t (sep i hi)

end MSSC.RAM.Flow.ReplayK
