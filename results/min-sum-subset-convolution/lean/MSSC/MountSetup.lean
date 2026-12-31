import MSSC.MountBase
import MSSC.MountSite
import MSSC.MountFacts
import MSSC.MountFit

/-! The protected source is the same one used by the moving
counter. The three writes specific to a stage are described by
the packet, the correction header and the reset of the working word. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle ScoreK BundleK SweepK CollectK

variable {n β k q i B j J I H W d x a b z count base : Nat} {f g h : Table n}
    {R S U : Nat → Prop} {v t : Mem} {p : Part n} {ps : List (Part n)}
    {xs : List Nat} {A : Plan n}

structure Setup (A : Plan n) (ps : List (Part n)) (i J B base β k q j H W d : Nat)
    (f g h : Table n) (R : Nat → Prop) (v : Mem) : Prop where
  positive : 1 ≤ n
  site : ∀ p ∈ ps, A.Site p i J B base
  apart : PacketApart ps A.pt A.keys
  read : ∀ p ∈ ps, ∃ a, Located p β k f g h q i j H W R v (A.root p) a (A.work p)
  cap : ∀ p ∈ ps, fixed R (A.root p-6) ∧ v (A.root p-6) = (p.genuine β k f g h).cap
  safe : ∀ p ∈ ps, ∀ l, fixed (A.stable ps i J B R) l →
    Exact.stable (familyRegion p.plan (A.work p) (A.root p) (J+1)) l
  directory : Directory R v H W d (ps.map A.root)

variable (s : A.Setup ps i J B base β k q j H W d f g h R v)
    (stored : Stored H W d j a b R v (A.state ps i J B d x count base xs))

end MSSC.RAM.Flow.MountK.Plan
