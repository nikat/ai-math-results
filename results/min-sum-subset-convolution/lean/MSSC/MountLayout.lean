import MSSC.MountLive
import MSSC.MountDir
import MSSC.MountSeed

/-! Reconstruct all packet and directory invariants for the actual
sweep program from the split locations and a flat patch tape. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle ScoreK BundleK SweepK CollectK

variable {n β k q i B j J I H W d x a b z count base : Nat} {f g h : Table n}
    {R S U : Nat → Prop} {v t : Mem} {p : Part n} {ps : List (Part n)}
    {xs : List Nat} {A : Plan n}

variable (s : A.Setup ps i J B base β k q j H W d f g h R v)
    (stored : Stored H W d j a b R v (A.state ps i J B d x count base xs))

include s stored

theorem Setup.layout (endAt : base ≤ a) (low : a ≤ x-9)
    (quiet : ∀ l, fixed R l → zone (x-9) l) (num : Data W (count : Int))
    (last : Addr H W x) :
    Layout ps β k f g h q i B j J H W d x (x-9) a b R v
      (A.state ps i J B d x count base xs)
      (A.live ps i J B d x count base xs R) (A.stable ps i J B R)
      (A.updated ps i J B d x count base xs v) A.root A.pt A.work A.keys count := by
  refine ⟨stored,install_supplies v _ R,fun _ hl => .inl hl,included,hold stored low quiet,
    s.fixed_off stored,s.directory_updated stored,s.clear stored,?_,s.pad stored,
    fun p hp => Nat.le_trans (s.site p hp).limit (Nat.le_trans endAt low),s.apart,
    ⟨head_live _ (.inl rfl),A.start_eq ps i J B d x count base xs v stored.nd⟩,
    ⟨head_live _ (.inr rfl),A.count_eq ps i J B d x count base xs v stored.nd⟩,
    num,?_,Nat.le_refl _,last⟩
  · intro p hp
    obtain ⟨a',ready⟩ := s.blank stored p hp
    exact ⟨a',J+1,ready⟩
  · have := stored.mid
    have := stored.sep
    omega

end MSSC.RAM.Flow.MountK.Plan
