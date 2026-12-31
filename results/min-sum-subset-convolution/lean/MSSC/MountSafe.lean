import MSSC.MountSetup

/-! Installation preserves the moving tables. Every mutable output
slot belongs to the patch list and so lies outside the fixed region. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle ScoreK BundleK SweepK CollectK

variable {n β k q i B j J I H W d x a b z count base : Nat} {f g h : Table n}
    {R S U : Nat → Prop} {v t : Mem} {p : Part n} {ps : List (Part n)}
    {xs : List Nat} {A : Plan n}

variable (s : A.Setup ps i J B base β k q j H W d f g h R v)
    (stored : Stored H W d j a b R v (A.state ps i J B d x count base xs))

include stored in
theorem off (l : Nat) (hl : l ∈ (A.state ps i J B d x count base xs).map Prod.fst) :
    ¬ R l := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hl
  exact stored.away e he

theorem in_state (l : Nat) (hl : l ∈ A.set ps i J B) :
    l ∈ (A.state ps i J B d x count base xs).map Prod.fst := by
  rw [state,List.map_append,List.map_append]
  exact List.mem_append_right _ (List.mem_append_left _ (A.set_sub ps i J B hl))

include stored

omit stored in
theorem Setup.anchor (_s : A.Setup ps i J B base β k q j H W d f g h R v)
    (stored : Stored H W d j a b R v (A.state ps i J B d x count base xs)) : Anchor R v (A.updated ps i J B d x count base xs v) := by
  intro l hl
  exact install_off _ _ _ (fun hm => off stored l hm hl)

include s in
theorem Setup.fixed_off (p : Part n) (hp : p ∈ ps) : ¬ R (slotOf A.pt A.keys p) := by
  apply off stored
  apply in_state
  apply (A.set_iff ps i J B _ (fun q hq => (s.site q hq).valid)).mpr
  exact ⟨p,hp,.inr (by unfold slotOf slot; omega)⟩

end MSSC.RAM.Flow.MountK.Plan
