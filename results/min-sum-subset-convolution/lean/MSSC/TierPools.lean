import MSSC.TierCapacity
import MSSC.TierGenuine

/-! Use the actual donor at every stage. Moving reports have nonzero
shifted residual, even when the unshifted values agree. -/
namespace MSSC.Covering.Tier.Plan
open Mixed Quota Join ExactFilter RAM.Flow

variable {n : Nat} (s : Plan n) (F : Fin n → Bool)
  (opened : Label n → Bool) (maps : Nat → MapSpec n)

variable (β k : Nat) (f g h : Table n) {J : Nat}

def encoder := event (AxisK.X β k f g h s.r) (AxisK.Y β k f g h s.r) (AxisK.Z β k f g h s.r)

def movers (J : Nat) := (List.range J).map
  (Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps))

theorem moving_small (ok : InRange β k h) (i : Nat) :
    ∀ e ∈ (Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i).events,
      Select.Small (n+β+7) e := by
  intro e he
  obtain ⟨c,_,mem⟩ := List.mem_flatMap.mp he
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
  exact roleEvent_small β f g k h s.r v.L v.R v.T ok.1 ok.2 1 (.inl v.apart)

theorem ready (ok : InRange β k h) (whole : s.Whole F) (hj : 0 < J) :
    ExactFilter.Ready (residual β f g k h) (n+β+7) (s.capacity F) J
      (s.movers F opened maps β k f g h J) (s.active F opened maps) := by
  refine ⟨hj,by omega,s.capacity_pos F,s.active_size F opened maps whole,
    fun x _ => genuine_bound β f g k h ok x,by rw [movers,List.length_map,List.length_range],?_,?_,?_⟩
  · intro P hP
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hP
    exact Nat.le_refl _
  · intro P hP e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hP
    exact (s.moving_small F opened maps β k f g h ok i e he).2
  · intro P hP e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hP
    exact decide_eq_true (s.moving_small F opened maps β k f g h ok i e he).1

theorem genuine_active :
    Readout.genuine s.r (s.encoder β k f g h) (s.probes F opened maps)
        (s.capacity F * (s.active F opened maps).length) =
      Joint.genuine (shiftedInputForm β f g k h s.r) (s.capacity F) (s.active F opened maps) := by
  rw [active,List.length_map]
  exact s.genuine_cells β k f g h F opened (s.stageMap F maps) (s.capacity F)

end MSSC.Covering.Tier.Plan
