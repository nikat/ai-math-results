import MSSC.MountLayout
import MSSC.MountStored

/-! The initialized packet slots are the only locations in the live
region that the tensor calls can update. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle ScoreK BundleK SweepK CollectK

variable {n β k q i B j J I H W d x a b z count base : Nat} {f g h : Table n}
    {R S U : Nat → Prop} {v t : Mem} {p : Part n} {ps : List (Part n)}
    {xs : List Nat} {A : Plan n}

variable (s : A.Setup ps i J B base β k q j H W d f g h R v)
    (stored : Stored H W d j a b R v (A.state ps i J B d x count base xs))

def region (A : Plan n) (ps : List (Part n)) (i J B d x count base : Nat)
    (xs : List Nat) (R : Nat → Prop) :=
  Avoid (A.live ps i J B d x count base xs R) (SweepK.slots ps A.pt A.keys)

include s

theorem Setup.below (l : Nat) (hl : l ∈ SweepK.slots ps A.pt A.keys) : l < base := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
  exact (s.site p hp).slot_lt

include stored

theorem Setup.preserve (l : Nat) (hl : fixed R l) :
    fixed (A.region ps i J B d x count base xs R) l := by
  refine ⟨⟨.inl hl.1,?_⟩,hl.2⟩
  intro mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  exact s.fixed_off stored p hp hl.1

theorem Setup.loaded (l : Nat) (lo : base ≤ l) (hi : l < base+xs.length) :
    fixed (A.region ps i J B d x count base xs R) l := by
  have eq := filled stored l lo hi
  exact ⟨⟨eq.1,fun mem => Nat.not_lt.mpr lo (s.below l mem)⟩,eq.2⟩

theorem Setup.prepared {ρ : Roles} (rd : AxisK.Prepared β k q f g h ρ v)
    (axes : ∀ l, axisKept n l → fixed R l) :
    AxisK.Prepared β k q f g h ρ (A.updated ps i J B d x count base xs v) :=
  prepared_transfer s.positive rd fun l hl => s.anchor stored l (axes l hl).1

end MSSC.RAM.Flow.MountK.Plan
