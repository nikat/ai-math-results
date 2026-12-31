import MSSC.ArchiveCells
import MSSC.ArchiveDesc
import MSSC.ArchiveControl

/-! The control directory, all generator banks and the split descriptors
occupy disjoint portions of the common block. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle MountK

variable {n J d cut floor b x D M C : Nat} {ps : List (Part n)} {A : MountK.Plan n}
    {G : Part n → Nat} {v : Mem}

def block (A : MountK.Plan n) (ps : List (Part n)) (G : Part n → Nat)
    (J d b D M C : Nat) :=
  controls ps A.root d b D M C ++
    ((ps.flatMap fun p => words (G p) (bases p J)) ++ ps.flatMap (desc A G J))

theorem Banks.nd (banks : Banks ps J d cut G) :
    ((ps.flatMap fun p => words (G p) (bases p J)).map Prod.fst).Nodup := by
  rw [List.map_flatMap]
  refine List.pairwise_flatMap.mpr ⟨fun _ _ => words_nodup ..,?_⟩
  apply banks.order.imp
  intro p q sep l hl k hk
  rw [words_mem] at hl hk
  omega

theorem Banks.range (banks : Banks ps J d cut G) {l : Nat}
    (mem : l ∈ (ps.flatMap fun p => words (G p) (bases p J)).map Prod.fst) :
    d+1+ps.length ≤ l ∧ l < cut := by
  rw [List.map_flatMap] at mem
  obtain ⟨p,hp,hit⟩ := List.mem_flatMap.mp mem
  rw [words_mem] at hit
  obtain ⟨lo,hi⟩ := banks.span p hp
  omega

variable (geo : Place A ps J d cut floor b x)
include geo

theorem Place.controls_nd (D M C : Nat) :
    ((controls ps A.root d b D M C).map Prod.fst).Nodup := by
  have lo := geo.lo
  rw [controls,List.map_cons,List.nodup_cons,List.map_append]
  refine ⟨?_,List.nodup_append.mpr ⟨words_nodup ..,words_nodup ..,?_⟩⟩
  · rw [List.mem_append,words_mem,words_mem]
    dsimp only
    omega
  · intro l hl k hk
    rw [words_mem] at hl hk
    simp only [List.length_cons,List.length_nil] at hl
    omega

theorem Place.controls_range {l : Nat}
    (mem : l ∈ (controls ps A.root d b D M C).map Prod.fst) :
    (l = 49 ∨ d-6 ≤ l) ∧ l < d+1+ps.length := by
  have lo := geo.lo
  rw [controls,List.map_cons,List.mem_cons,List.map_append,List.mem_append,
    words_mem,words_mem] at mem
  simp only [List.length_cons,List.length_map,List.length_nil] at mem
  omega

theorem Place.block_nd (banks : Banks ps J d cut G) (D M C : Nat) :
    ((block A ps G J d b D M C).map Prod.fst).Nodup := by
  rw [block,List.map_append,List.map_append]
  refine List.nodup_append.mpr ⟨geo.controls_nd D M C,
    List.nodup_append.mpr ⟨banks.nd,geo.desc_nd G,?_⟩,?_⟩
  · intro l hl k hk
    have left := banks.range hl
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hk
    have right := geo.desc_range G he
    omega
  · intro l hl k hk
    have left := geo.controls_range hl
    rcases List.mem_append.mp hk with bank | descs
    · have right := banks.range bank
      omega
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp descs
      have right := geo.desc_range G he
      have := geo.first
      omega

theorem Place.block_range (banks : Banks ps J d cut G) {e : Nat × Nat}
    (he : e ∈ block A ps G J d b D M C) :
    (e.1 = 49 ∨ d-6 ≤ e.1) ∧ e.1 < floor := by
  have first := geo.first
  have before := geo.before
  rw [block,List.mem_append,List.mem_append] at he
  rcases he with ctrl | bank | descs
  · have range := geo.controls_range (List.mem_map_of_mem ctrl)
    omega
  · have range := banks.range (List.mem_map_of_mem bank)
    omega
  · have range := geo.desc_range G descs
    omega

theorem Place.cells (_banks : Banks ps J d cut G)
    (hv : ∀ e ∈ block A ps G J d b D M C, v e.1 = e.2)
    (β k : Nat) (f g h : Table n) : Cells A ps J G β k f g h v := by
  constructor
  · intro p hp
    apply words_tape
    intro e he
    exact hv e (List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨p,hp,he⟩)))
  · intro p hp
    exact geo.desc_spec G (fun e he => hv e (List.mem_append_right _
      (List.mem_append_right _ he))) p hp β k f g h

end MSSC.RAM.Flow.ArchiveK
