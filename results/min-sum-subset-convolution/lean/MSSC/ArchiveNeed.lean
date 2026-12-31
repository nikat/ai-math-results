import MSSC.ArchivePlace

/-! The axes, the generator interval and each split's own descriptor
contain every address needed by its moving reader. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ScoreK BundleK MountK

variable {n i J d cut floor x a b : Nat}
    {p : Part n} {ps : List (Part n)} {A : MountK.Plan n}

variable (g : Place A ps J d cut floor b x)
include g

theorem Place.axes : ∀ l, axisKept n l → fixed (region A ps J d cut b x) l := by
  intro l hl
  have range : l ≤ 42 ∨ 80 ≤ l := by
    have pow := g.axis
    unfold axisKept at hl
    omega
  exact ⟨⟨.inl hl,by omega⟩,by omega⟩

theorem Place.local_fixed (hp : p ∈ ps) {l : Nat} (hl : localRead A J p l) :
    fixed (region A ps J d cut b x) l := by
  have low := (g.range hp hl).1
  have lo := g.lo
  have idx := g.index p hp
  have mid := g.first
  exact ⟨⟨.inr (.inr (.inr (.inr (.inl ⟨p,hp,hl⟩)))),by omega⟩,by omega⟩

theorem Place.cap_fixed (p : Part n) (hp : p ∈ ps) :
    fixed (region A ps J d cut b x) (A.root p-6) := by
  apply g.local_fixed hp
  left
  have lo := g.low p hp
  unfold Plan.setup offset at *
  omega

theorem Place.need (hp : p ∈ ps) (hi : i < J)
    (gen : d ≤ a) (endAt : a+(p.maps i).bits ≤ cut) :
    ∀ l, needs p i (J-1-i) (A.root p) a l → fixed (region A ps J d cut b x) l := by
  intro l hl
  rcases hl with axes | generators | header | first | source
  · exact g.axes l axes
  · have lo := g.lo
    exact ⟨⟨.inr (.inr (.inr (.inl (by omega)))),by omega⟩,by omega⟩
  · apply g.local_fixed hp
    left
    have lo := g.low p hp
    unfold Plan.setup offset at *
    omega
  · exact g.local_fixed hp (.inr (.inl first))
  · exact g.local_fixed hp (.inr (.inr source))

end MSSC.RAM.Flow.ArchiveK
