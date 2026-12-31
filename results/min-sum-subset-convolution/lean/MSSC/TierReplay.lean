import MSSC.TierCover
import MSSC.TierSupport
import MSSC.TierTrials

/-! Full list-level replay with a separate filter for each split
occurrence. Different splits may use different linear masks. -/
namespace MSSC.Covering.Tier
open Mixed Cells RAM

structure Schedule (n : Nat) where
  policy : Policy
  seed : List Tint → List Nat → MapSpec n
  select : List Tint → List Nat → Selection n
  later : Plan n → Nat → MapSpec n
  stages : Nat
  pos : 0 < stages

namespace Schedule
variable {n : Nat} (u : Schedule n) (β : Nat) (f g : Table n) (k : Nat) (h : Table n)

def plans := allPlans n u.policy u.seed u.select

def masks (s : Plan n) : Nat → MapSpec n
  | 0 => s.D
  | j+1 => u.later s j

def filtered := u.plans.flatMap fun s =>
  s.keptGroups s.alternating (u.masks s) β k f g h u.stages u.pos s.alternating_whole

theorem filtered_spec :
    (∀ c ∈ u.filtered β f g k h, (∀ x ∈ c, Legal x) ∧ (c.map (residual β f g k h)).sum = 0) ∧
    (∀ x, Legal x → residual β f g k h x = 0 → x ∈ (u.filtered β f g k h).flatten) := by
  constructor
  · intro c hc
    obtain ⟨s,_,mem⟩ := List.mem_flatMap.mp hc
    exact (s.kept_spec s.alternating (u.masks s) β k f g h u.pos s.alternating_whole).1 c mem
  · intro x hx hz
    have cover := (all_perm u.policy u.seed u.select).mem_iff.mpr
      ((taskCover n u.policy).complete x hx)
    obtain ⟨s,hs,hit⟩ := List.mem_flatMap.mp cover
    have yes := (s.kept_spec s.alternating (u.masks s) β k f g h u.pos s.alternating_whole).2
      x hit hz
    obtain ⟨c,hc,hx⟩ := List.mem_flatten.mp yes
    exact List.mem_flatten.mpr ⟨c,List.mem_flatMap.mpr ⟨s,hs,hc⟩,hx⟩

def replay : ReplaySchedule n :=
  fun l y => (u.filtered β f g l y).map directRow

theorem replay_valid : MomentRows β f g (u.replay β f g) := by
  intro l _ y _
  obtain ⟨sound,keep⟩ := u.filtered_spec β f g l y
  constructor
  · intro row hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    exact sound c hc
  · intro x hx hz
    rw [replay,List.map_map]
    change x ∈ ((u.filtered β f g l y).map id).flatten
    rw [List.map_id]
    exact keep x hx hz

theorem replay_correct (hf : Bounded β f) (hg : Bounded β g) :
    result β (replayReport β f g (u.replay β f g)) = reference f g :=
  (u.replay_valid β f g).correct hf hg

end Schedule
end MSSC.Covering.Tier
