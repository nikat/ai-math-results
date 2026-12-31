import MSSC.SpliceBlock
import MSSC.SpliceWords

/-! The installation package only touches destinations above the low
registers, outside the axis data and below the archive ceiling. -/
namespace MSSC.RAM.Flow.SpliceK
open Covering Covering.Bundle ArchiveK MountK

variable {n H W J d cut floor b x D M C dir β cap : Nat} {A : MountK.Plan n}
    {ps : List (Part n)} {G : Part n → Nat} {R : Nat → Patch}
    (geo : Place A ps J d cut floor b x) (banks : Banks ps J d cut G)

include geo banks

theorem package_range (endAt : b+(file b (entries R J)).length ≤ x-10)
    {e : Nat × Nat} (he : e ∈ package A ps G J d b D M C x dir β cap R) :
    16 ≤ e.1 ∧ e.1 ≤ x := by
  have lo := geo.lo
  have first := geo.first
  have before := geo.before
  have next := geo.next
  rw [package,List.mem_append,List.mem_append] at he
  rcases he with ctrl | localData | image
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ctrl
    rcases ctrl with rfl | rfl | rfl <;> dsimp <;> omega
  · have := geo.block_range banks localData
    omega
  · have := (words_mem _ _ _).mp (List.mem_map_of_mem image)
    omega

theorem package_off (endAt : b+(file b (entries R J)).length ≤ x-10)
    {e : Nat × Nat} (he : e ∈ package A ps G J d b D M C x dir β cap R) :
    ¬ BundleK.axisKept n e.1 :=
  fun axis => geo.package_off banks endAt D M C dir β cap axis (List.mem_map_of_mem he)

theorem package_fit (last : Addr H W x) (hj : 0 < J)
    (bits : ∀ p ∈ ps, ∀ i < J, 2*n+2*(p.maps i).bits+7 ≤ W)
    (whole : ∀ p ∈ ps, p.plan.Whole p.field)
    (dd : Data W (D : Int)) (dm : Data W (M : Int)) (dc : Data W (C : Int))
    (patches : ∀ i < J, ∀ e ∈ R i, e.1 < b ∧ Data W (e.2 : Int))
    (endAt : b+(file b (entries R J)).length ≤ x-10)
    (dir_le : dir ≤ b) (bound : Data W (↑(n+β+7 : Nat))) (size : Data W (cap : Int)) :
    ∀ e ∈ package A ps G J d b D M C x dir β cap R,
      16 ≤ e.1 ∧ e.1 ≤ x ∧ Data W (e.2 : Int) := by
  intro e he
  obtain ⟨lo,hi⟩ := package_range geo banks endAt he
  refine ⟨lo,hi,?_⟩
  rw [package,List.mem_append,List.mem_append] at he
  rcases he with ctrl | localData | image
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ctrl
    rcases ctrl with rfl | rfl | rfl
    · exact bound
    · exact size
    · exact (last.down (j:=dir) (by omega)).data
  · exact block_fit geo banks last hj bits whole dd dm dc e localData
  · exact file_fit last patches endAt _ (words_val _ _ image)

end MSSC.RAM.Flow.SpliceK
