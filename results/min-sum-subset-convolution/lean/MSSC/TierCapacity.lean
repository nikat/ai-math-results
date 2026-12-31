import MSSC.TierStages
import MSSC.TierUniform
import MSSC.TierFiber

/-! The product formula for the capacity of a probe cell gives the
same value for every realized key. It also gives the exact number of
cells without enumerating the cuts. -/
namespace MSSC.Covering.Tier.Plan
open Mixed Quota Join ExactFilter RAM.Flow

variable {n : Nat} (s : Plan n) (F : Fin n → Bool)
  (opened : Label n → Bool) (maps : Nat → MapSpec n)

def Whole :=
  ∀ p ∈ s.jp, ∀ i ∈ p.positions, ∀ j ∈ p.positions, F i = F j

theorem fiber_capacity (whole : s.Whole F) {z : Label n} (hz : z ∈ s.cellKeys F) :
    (s.cellCuts F z).length = s.capacity F :=
  (s.fiber_size hz).trans (s.freeParts_volume F hz whole)

theorem probes_size (whole : s.Whole F) {c : ProbeCell n} (hc : c ∈ s.probes F opened maps) :
    c.cuts.length = s.capacity F := by
  obtain ⟨z,hz,rfl⟩ := (s.mem_cells F opened (s.stageMap F maps)).mp hc
  exact s.fiber_capacity F whole hz

theorem probes_total (whole : s.Whole F) :
    (s.probes F opened maps).length * s.capacity F = partCount s.B := by
  have len := (s.probes_perm F opened maps).length_eq
  rw [List.length_flatMap,List.map_congr_left (g:=fun _ => s.capacity F)
    (fun _ hc => s.probes_size F opened maps whole hc),List.map_const',
    List.sum_replicate_nat,cuts,splitCuts_length] at len
  exact len

theorem probes_length (whole : s.Whole F) :
    (s.probes F opened maps).length = partCount s.B / s.capacity F := by
  rw [←s.probes_total F opened maps whole,Nat.mul_div_cancel _ (s.capacity_pos F)]

def active := ((s.probes F opened maps).filter ProbeCell.opened).map ProbeCell.cuts

theorem active_size (whole : s.Whole F) :
    ∀ c ∈ s.active F opened maps, c.length ≤ s.capacity F := by
  intro c hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  exact Nat.le_of_eq (s.probes_size F opened maps whole (List.mem_filter.mp hx).1)

end MSSC.Covering.Tier.Plan
