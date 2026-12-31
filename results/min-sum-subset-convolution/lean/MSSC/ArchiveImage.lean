import MSSC.ArchiveBlock
import MSSC.ArchiveTape

/-! A single list of writes initializes both readers, all trials
and the stage-independent directory pointer from prepared axes. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ScoreK BundleK MountK

variable {n β k q i B j J H W d cut floor x a b z count base : Nat} {f g h : Table n}
    {v : Mem} {p : Part n} {ps : List (Part n)} {A : MountK.Plan n}
variable {G : Part n → Nat} {ρ : Roles} {cap D M C : Nat}

variable {R : Nat → Patch} {dir : Nat}

def package (A : MountK.Plan n) (ps : List (Part n)) (G : Part n → Nat)
    (J d b D M C x dir β cap : Nat) (R : Nat → Patch) : Patch :=
  [(56,n+β+7),(57,cap),(x-10,dir)] ++
    (block A ps G J d b D M C ++ words b (file b (entries R J)))

structure Loaded (A : MountK.Plan n) (ps : List (Part n)) (G : Part n → Nat)
    (J d b D M C x dir β k cap q : Nat) (R : Nat → Patch) (f g h : Table n)
    (ρ : Roles) (v : Mem) : Prop where
  ctrl : ∀ e ∈ controls ps A.root d b D M C, v e.1 = e.2
  data : Cells A ps J G β k f g h v
  read : QuotaK.Tape v b (file b (entries R J))
  ptr : v (x-10) = dir
  bound : v 56 = ↑(n+β+7 : Nat)
  size : v 57 = cap
  inputs : AxisK.Prepared β k q f g h ρ v

variable (geo : Place A ps J d cut floor b x) (banks : Banks ps J d cut G)
    (endAt : b+(file b (entries R J)).length ≤ x-10)
include geo banks endAt

theorem Place.package_nd (D M C dir β cap : Nat) :
    ((package A ps G J d b D M C x dir β cap R).map Prod.fst).Nodup := by
  have lo := geo.lo
  have first := geo.first
  have before := geo.before
  have next := geo.next
  rw [package,List.map_append,List.map_append]
  refine List.nodup_append.mpr ⟨?_,List.nodup_append.mpr
    ⟨geo.block_nd banks D M C,words_nodup ..,?_⟩,?_⟩
  · simp [show 56 ≠ x-10 by omega,show 57 ≠ x-10 by omega]
  · intro l hl j hj
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hl
    have := geo.block_range banks he
    rw [words_mem] at hj
    omega
  · intro l hl j hj
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases List.mem_append.mp hj with hit | hit
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hit
      have := geo.block_range banks he
      omega
    · rw [words_mem] at hit
      omega

theorem Place.package_off (D M C dir β cap : Nat) {l : Nat} (hl : axisKept n l) :
    l ∉ (package A ps G J d b D M C x dir β cap R).map Prod.fst := by
  have := geo.start
  have := geo.first
  have := geo.before
  have := geo.next
  have := geo.axis
  unfold axisKept at hl
  rw [package,List.map_append,List.map_append,List.mem_append,List.mem_append]
  rintro (reg | hit | hit)
  · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at reg
    omega
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hit
    have := geo.block_range banks he
    omega
  · rw [words_mem] at hit
    omega


theorem Place.load (D M C dir cap : Nat) (inputs : AxisK.Prepared β k q f g h ρ v) :
    Loaded A ps G J d b D M C x dir β k cap q R f g h ρ
      (install v (package A ps G J d b D M C x dir β cap R)) := by
  have set := install_at v _ (geo.package_nd banks endAt D M C dir β cap)
  have fixed := fun e (he : e ∈ block A ps G J d b D M C) =>
    set e (List.mem_append_right _ (List.mem_append_left _ he))
  refine ⟨fun e he => fixed e (List.mem_append_left _ he),geo.cells banks fixed β k f g h,
    words_tape _ _ _ (fun e he => set e (List.mem_append_right _ (List.mem_append_right _ he))),
    set (x-10,dir) (by simp [package]),set (56,n+β+7) (by simp [package]),
    set (57,cap) (by simp [package]),prepared_transfer (by have := geo.npos; omega) inputs ?_⟩
  exact fun l hl => install_off _ _ _ (geo.package_off banks endAt D M C dir β cap hl)

end MSSC.RAM.Flow.ArchiveK
