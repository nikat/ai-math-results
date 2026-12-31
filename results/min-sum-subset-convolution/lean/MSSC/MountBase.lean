import MSSC.MountPlan

/-! Extend the read-only part of a trial by exactly its writable
packet fields. The tensor pass can also read the loaded directory
and all the initial values until it finishes collecting. -/
namespace MSSC.RAM.Flow.MountK
open Covering Covering.Bundle ScoreK BundleK SweepK CollectK

variable {n β k q i B j J I H W d x a b z : Nat} {f g h : Table n}
    {R S U : Nat → Prop} {v t : Mem} {p : Part n} {ps : List (Part n)}
    {ls : List (Join.Label n)} {slots : List Nat}

namespace Plan

variable (A : Plan n) (ps : List (Part n)) (i J B : Nat)

def stable (R : Nat → Prop) (l : Nat) := R l ∨ l ∈ A.set ps i J B

variable (d x count base : Nat) (xs : List Nat)

def live (R : Nat → Prop) (l : Nat) :=
  R l ∨ l ∈ (A.state ps i J B d x count base xs).map Prod.fst

variable {A ps i J B d x count base xs}


structure Site (A : Plan n) (p : Part n) (i J B base : Nat) : Prop where
  keys : (A.keys p).Perm p.keys
  low : 80 ≤ A.pt p
  mid : A.pt p+2*(A.keys p).length+8 ≤ A.work p
  room : PayK.reservedLimit n (A.work p) (2^(p.maps i).bits) (A.keys p).length B ≤ A.setup p J
  endAt : A.root p + 3 ≤ base

variable (site : A.Site p i J B base)

include site

theorem Site.gap : A.work p+2^(p.maps i).bits ≤ A.setup p J := by
  have room := site.room
  unfold PayK.reservedLimit PayK.payLimit at room
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right ..)
    (Nat.le_add_right ..)) (Nat.le_add_right ..)) (Nat.le_trans (Nat.le_add_right ..) room)

theorem Site.valid : offset J+3 ≤ A.root p := by
  have pos : 0 < A.setup p J := Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_add_left ..)) site.gap
  unfold setup at pos
  omega

theorem Site.limit : A.pt p+2*(A.keys p).length+8 ≤ base :=
  Nat.le_trans site.mid (Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans site.gap
    (Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Nat.sub_le ..)
      (Nat.le_trans (Nat.le_add_right ..) site.endAt)))))

theorem Site.slot_lt : slotOf A.pt A.keys p < base := by
  have := site.limit
  unfold slotOf slot
  omega

end Plan
end MSSC.RAM.Flow.MountK
