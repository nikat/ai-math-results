import MSSC.MountSafe

/-! Live addresses are either inherited or explicitly installed.
All installed words lie below the saved tensor pointer. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle ScoreK BundleK SweepK CollectK

variable {n β k q i B j J I H W d x a b z count base : Nat} {f g h : Table n}
    {R S U : Nat → Prop} {v t : Mem} {p : Part n} {ps : List (Part n)}
    {xs : List Nat} {A : Plan n}

variable (s : A.Setup ps i J B base β k q j H W d f g h R v)
    (stored : Stored H W d j a b R v (A.state ps i J B d x count base xs))

include stored in
theorem hold (low : a ≤ x-9)
    (quiet : ∀ l, fixed R l → zone (x-9) l) :
    ∀ l, fixed (A.live ps i J B d x count base xs R) l → zone (x-9) l := by
  rintro l ⟨hl,ne⟩
  rcases hl with h | h
  · exact quiet l ⟨h,ne⟩
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    obtain ⟨lo,hi,_⟩ := stored.safe e he
    unfold zone
    omega

theorem included (l : Nat) (h : A.stable ps i J B R l) :
    A.live ps i J B d x count base xs R l :=
  h.imp_right (in_state l)

theorem head_live (l : Nat) (h : l = d-1 ∨ l = d-2) :
    A.live ps i J B d x count base xs R l := by
  right
  rw [state,List.map_append]
  apply List.mem_append_left
  rcases h with rfl | rfl
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_self

include stored in
theorem filled (l : Nat) (hl : base ≤ l) (hu : l < base+xs.length) :
    fixed (A.live ps i J B d x count base xs R) l := by
  have mem : l ∈ (A.state ps i J B d x count base xs).map Prod.fst := by
    rw [state,List.map_append,List.map_append]
    exact List.mem_append_right _ (List.mem_append_right _ ((words_mem _ _ _).mpr ⟨hl,hu⟩))
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  exact ⟨.inr mem,by have := (stored.safe e he).1; omega⟩

end MSSC.RAM.Flow.MountK.Plan
