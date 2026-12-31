import MSSC.ArchiveSafe
import MSSC.ArchiveApart

/-! The common read-only region covers the axes, global controls,
all generators, the per-split controls and the archive after b. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ScoreK BundleK MountK

variable {n β k q i B j J H W d cut floor x a b z count base : Nat} {f g h : Table n}
    {v : Mem} {p : Part n} {ps : List (Part n)} {A : MountK.Plan n}

def localRead (A : MountK.Plan n) (J : Nat) (p : Part n) (l : Nat) :=
  A.setup p J+4 ≤ l ∧ l ≤ A.root p-6 ∨ l = A.root p+1 ∨
    A.root p+3 ≤ l ∧ l < ShapeK.base p.plan (A.root p)

def keep (A : MountK.Plan n) (ps : List (Part n)) (J d cut b x l : Nat) :=
  axisKept n l ∨ l = 49 ∨ d-6 ≤ l ∧ l ≤ d-3 ∨ d ≤ l ∧ l < cut ∨
    (∃ p ∈ ps, localRead A J p l) ∨ b ≤ l ∧ l < x-9

abbrev region (A : MountK.Plan n) (ps : List (Part n)) (J d cut b x : Nat) :=
  Exact.stable (keep A ps J d cut b x)

structure Place (A : MountK.Plan n) (ps : List (Part n)) (J d cut floor b x : Nat) : Prop where
  npos : 3 ≤ n
  start : 135*2^n+6 ≤ d
  first : d+1+ps.length ≤ cut
  before : cut ≤ floor
  next : floor ≤ b
  last : b ≤ x-10
  index : ∀ p ∈ ps, cut ≤ A.pt p
  room : ∀ p ∈ ps, A.pt p+2*(A.keys p).length+8 ≤ A.work p
  mid : ∀ p ∈ ps, A.work p ≤ A.setup p J
  low : ∀ p ∈ ps, offset J+3 ≤ A.root p
  high : ∀ p ∈ ps, KeyK.within p.plan (A.root p) ≤ floor
  order : ps.Pairwise fun p q => KeyK.within p.plan (A.root p) ≤ A.pt q

variable (geo : Place A ps J d cut floor b x)
include geo

theorem Place.sep : A.Separated ps :=
  geo.order.imp (fun h => .inl h)

theorem Place.range {l : Nat} (hp : p ∈ ps) (hl : localRead A J p l) :
    A.pt p ≤ l ∧ l < KeyK.within p.plan (A.root p) := by
  have := geo.room p hp
  have mid := geo.mid p hp
  unfold localRead at hl
  unfold Plan.setup at mid hl
  rw [ShapeK.base_eq] at hl
  rw [KeyK.within_eq]
  omega

theorem Place.lo : 100 ≤ d := by
  have := geo.start
  have := Nat.two_pow_pos n
  omega

theorem Place.axis : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) geo.npos

end MSSC.RAM.Flow.ArchiveK
