import MSSC.BundlePart

/-! All splits of a task use one joint potential. The common capacity
and the role assignment are the only profile data needed here. -/
namespace MSSC.Covering.Bundle
open Tier Mixed ExactFilter RAM.Flow

variable {n J K i V t L : Nat} {r : Roles} (β k : Nat) (f g h : Table n)
    (ps : List (Part n))

theorem small (ok : InRange β k h) (i : Nat) :
    ∀ e ∈ (pool β k f g h ps i).events, Select.Small (n+β+7) e := by
  intro e he
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp he
  exact p.plan.moving_small p.field p.opened p.maps β k f g h ok i e hp

theorem ready (ok : InRange β k h) (uniform : Uniform ps r K) (ne : ps ≠ []) (hj : 0 < J) :
    ExactFilter.Ready (residual β f g k h) (n+β+7) K J
      (movers β k f g h ps J) (active ps) := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ps ne
  have pos := p.plan.capacity_pos p.field
  rw [(uniform p hp).2.2] at pos
  refine ⟨hj,by omega,pos,?_,fun x _ => genuine_bound β f g k h ok x,
    by rw [movers,List.length_map,List.length_range],?_,?_,?_⟩
  · intro c hc
    obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp hc
    obtain ⟨_,whole,eq⟩ := uniform v hv
    rw [←eq]
    exact v.plan.active_size v.field v.opened v.maps whole c mem
  · intro P hP
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hP
    exact Nat.le_refl _
  · intro P hP e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hP
    exact (small β k f g h ps ok i e he).2
  · intro P hP e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hP
    exact decide_eq_true (small β k f g h ps ok i e he).1

def factors (r : Roles) (K J : Nat) :=
  ExactFilter.selected (shiftedInputForm β f g k h r) (n+β+7) K J
    (movers β k f g h ps J) (active ps)

end MSSC.Covering.Bundle
