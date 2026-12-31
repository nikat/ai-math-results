import MSSC.MountSetup

/-! The installation tape has the same number of writes for every
permutation of the split labels. The packet sites give bounds on
all the control, header and payload writes. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle ScoreK BundleK SweepK CollectK

variable {n β k q i B j J H W d x a b count base : Nat} {f g h : Table n}
    {R : Nat → Prop} {v : Mem} {ps : List (Part n)} {xs : List Nat} {A : Plan n}
    (s : A.Setup ps i J B base β k q j H W d f g h R v)

include s

theorem Setup.state_length (x count : Nat) (xs : List Nat) :
    (A.state ps i J B d x count base xs).length =
      2+(2*(ps.map fun p => p.keys.length).sum+13*ps.length+xs.length) := by
  rw [Plan.state_length,List.map_congr_left (g:=fun p => p.keys.length)
    (fun p hp => (s.site p hp).keys.length_eq)]

theorem Setup.stored
    (table : v (d-3) = b) (index : v (b+j) = a)
    (num : v (a-1) = ↑(2+(2*(ps.map fun p => p.keys.length).sum+13*ps.length+xs.length) : Nat))
    (mid : d ≤ b) (sep : b+j < a-1)
    (tape : QuotaK.Tape v a (SweepK.pairs (A.state ps i J B d x count base xs)))
    (far : Addr H W (a+2*(A.state ps i J B d x count base xs).length))
    (nd : ((A.state ps i J B d x count base xs).map Prod.fst).Nodup)
    (protect : ∀ l, l = 49 ∨ l = d-3 ∨ l = b+j ∨
      a-1 ≤ l ∧ l < a+2*(A.state ps i J B d x count base xs).length → R l)
    (away : ∀ e ∈ A.state ps i J B d x count base xs, ¬ R e.1)
    (low : d ≤ base) (high : base+xs.length ≤ a)
    (last : Addr H W x) (size : Data W (count : Int))
    (fit : ∀ y ∈ xs, Data W (y : Int))
    (bits : ∀ p ∈ ps, 2*n+2*(p.maps i).bits+7 ≤ W) :
    SweepK.Stored H W d j a b R v (A.state ps i J B d x count base xs) := by
  refine ⟨s.directory.base,table,index,?_,s.directory.low,mid,sep,tape,far,?_,nd,protect,away⟩
  · rwa [s.state_length x count xs]
  · exact A.state_fit ps i J B d x count base xs s.directory.low low high
      (far.down (by omega)) last size fit (fun p hp => (s.site p hp).low)
      (fun p hp => (s.site p hp).mid) (fun p hp => (s.site p hp).room)
      (fun p hp => (s.site p hp).endAt) bits

end MSSC.RAM.Flow.MountK.Plan
