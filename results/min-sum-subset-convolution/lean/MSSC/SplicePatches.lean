import MSSC.SpliceSize
import MSSC.SpliceFit

/-! A separate check on the image of every trial stage, including the
temporary expansion pointers and the words of the task directory. -/
namespace MSSC.RAM.Flow.SpliceK
open ArchiveK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK PanelK.Design
open RingK FoldK FuseK ScoreK BundleK

variable {n s r w K N digit β k cap J H W T t₀ d cut floor x b dir e i : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles} {f g h : Table n}
    {A : MountK.Plan n} {G : Part n → Nat} {v : Mem}
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)

variable (geo : Place A ps J d cut floor b x)
    (sites : ∀ y, floor ≤ y → ∀ i < J, ∀ p ∈ ps, A.Site p i J (ChunkK.storage n (A.keys p).length) y)
    (ready : ChunkK.Ready Z sheets A ps β cap d floor dir b x e H W t₀ T)

include geo sites ready in
theorem patches_fit :
    ∀ i < J, ∀ a ∈ ChunkK.patches Z sheets A ps cap d x dir i, a.1 < b ∧ Data W (a.2 : Int) := by
  intro i hi
  rw [ChunkK.patches,dite_eq_left hi]
  let U := sheets i hi
  let base := U.family.imageBase Z dir
  have fit : U.Fits Z ps β J cap H W floor dir b x e := ready.fits i hi
  obtain ⟨left,right⟩ := U.family.image_fit Z A.target U.z fit.left fit.right
  have loc := sites base left i hi
  have bits := fun p hp => ready.width p hp i hi
  have bound := ChunkK.bounds geo fit loc bits
  have := geo.first
  have := geo.before
  have := geo.last
  have count := U.family.jobs_le_cells Z A.target U.z base
  have check := A.state_fit ps i J 0 d x (U.family.allTasks Series.emptyPorts).length base
    (U.family.cells Z A.target U.z base) geo.lo (by unfold base; omega) right
    (bound.last.down (by unfold base; omega)) bound.last
    (bound.last.down (by unfold base at count; omega)).data bound.words
    (fun p hp => (loc p hp).low) (fun p hp => (loc p hp).mid)
    (fun p hp => (ChunkK.site_zero (loc p hp)).room) (fun p hp => (loc p hp).endAt) bits
  exact fun a ha => (check a ha).2

end MSSC.RAM.Flow.SpliceK
