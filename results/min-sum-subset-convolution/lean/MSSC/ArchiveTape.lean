import MSSC.ArchiveSetup

/-! Select an installation by its countdown. The patch destinations
are all strictly below the protected archive. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ScoreK BundleK MountK

variable {n β k q i B j J H W d cut floor x a b z count base : Nat} {f g h : Table n}
    {v : Mem} {p : Part n} {ps : List (Part n)} {A : MountK.Plan n}

variable {R : Nat → Patch} {xs : List Nat}
variable (geo : Place A ps J d cut floor b x)
include geo

theorem Place.tape (hi : i < J)
    (setup : A.Setup ps i J B base β k q (J-1-i) H W d f g h (region A ps J d cut b x) v)
    (table : v (d-3) = b)
    (read : QuotaK.Tape v b (file b (entries R J)))
    (endAt : b+(file b (entries R J)).length ≤ x-10)
    (state : R i = A.state ps i J B d x count base xs)
    (len : count ≤ xs.length) (le : floor ≤ base) (high : base+xs.length ≤ b)
    (last : Addr H W x) :
    ∃ a, A.Tape ps i J B d x count base a b (J-1-i) H W xs
      (region A ps J d cut b x) v := by
  have nth := entries_at R hi
  rw [state] at nth
  obtain ⟨a,idx,num,sep,bound,upto,payload⟩ := fetch read nth
  rw [setup.state_length] at num upto
  have start := geo.lo
  have mid := geo.first
  have before := geo.before
  have after := geo.next
  have base_le : d ≤ base := by omega
  have end_le : a+2*Plan.size ps xs ≤ x-10 := Nat.le_trans upto endAt
  refine ⟨a,table,idx,num,by omega,sep,payload,
    A.state_nodup ps i J B d x count base xs setup.site geo.ordered start
      (fun p hp => Nat.le_trans (by omega : d ≤ cut) (geo.index p hp)) base_le,
    ?_,geo.away setup.site le high,base_le,by omega,end_le,
    (last.down (j:=count) (by omega)).data,last⟩
  intro l hl
  rcases hl with rfl | rfl | rfl | ht
  · exact setup.directory.reg
  · exact geo.control (by omega) (by omega)
  · exact (geo.tail (by omega) (by omega)).1
  · exact (geo.tail (by omega) (by omega)).1

end MSSC.RAM.Flow.ArchiveK
