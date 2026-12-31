import MSSC.ArchiveSheet

/-! Reconstruct a full stage with a constant pointer at x−10 and
a stream base that may change between calls. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK PanelK.Design
open RingK FoldK FuseK ScoreK BundleK

variable {n s r w K N digit β k cap J H W T t₀ d cut floor x b dir e i : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles} {f g h : Table n}
    {A : MountK.Plan n} {G : Part n → Nat} {v : Mem}
    {Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit}
    {U : Sheet n i K w L} {D M C : Nat} {R : Nat → Patch}

variable (geo : Place A ps J d cut floor b x)
    (loaded : Loaded A ps G J d b D M C x dir β k cap (trialBits n β J) R f g h ρ v)
    (tables : BundleK.Tables ps β k f g h (trialBits n β J) J H W (region A ps J d cut b x) v A.root)
    (fit : U.Fits Z ps β J cap H W floor dir b x e)
    (site : ∀ p ∈ ps, A.Site p i J (quotaFor ps J cap i) (U.family.imageBase Z dir))

include geo fit site in
theorem Place.bounds (width : ∀ p ∈ ps, 2*n+2*(p.maps i).bits+7 ≤ W) :
    U.family.Bounds Z A.target U.z (U.family.imageBase Z dir) H W x := by
  have := geo.before
  have := geo.first
  have := geo.start
  have := geo.last
  obtain ⟨left,right⟩ := U.family.image_fit Z A.target U.z fit.left fit.right
  refine ⟨by omega,by omega,fit.out,fit.far,fit.powerFit,?_,?_,fit.capL,fit.capR,fit.capC⟩
  · rw [fit.parts]; exact width
  · rw [fit.parts]; exact fun p hp => (site p hp).slot_lt

include geo in
theorem Place.targets : ∀ p ∈ ps, 135*2^n ≤ A.target p := by
  intro p hp
  have := geo.index p hp
  have := geo.first
  have := geo.start
  unfold MountK.Plan.target CollectK.slotOf CollectK.slot
  omega


include geo fit site loaded tables in
theorem Place.call (hi : i < J) (same : Z.T = L.T) (hs : 2 ≤ s)
    (state : R i = U.patch Z A ps J cap d x dir)
    (endAt : b+(file b (entries R J)).length ≤ x-10)
    (width : ∀ p ∈ ps, 2*n+2*(p.maps i).bits+7 ≤ W)
    (bits : (n+β+2)^groupWidthDegree (combined w (Kron.factors Z.plan)).widthConstant
      (24*J+1) digit e ≤ W)
    (ok : Uniform ps ρ cap) :
    ∃ a, A.Stage U.family Z ps β k (trialBits n β J) (J-1-i) J (quotaFor ps J cap i) H W
      d x a b U.z (U.family.imageBase Z dir) (24*J+1) (min cap.log2 (bitWidth J cap*(i+1))) e
      f g h ρ (region A ps J d cut b x) v := by
  have bound := geo.bounds fit site width
  have setup := geo.setup hi site loaded.ctrl tables loaded.data bound.last
  obtain ⟨left,right⟩ := U.family.image_fit Z A.target U.z fit.left fit.right
  obtain ⟨a,tape⟩ := geo.tape hi setup (geo.ctrl_ptr loaded.ctrl) loaded.read endAt state
    (U.family.jobs_le_cells Z _ _ _) left right bound.last
  have := geo.last
  have := geo.lo
  have := geo.first
  have := geo.before
  have := geo.next
  exact ⟨a,fit.parts,same,hs,bound,setup,tape,geo.zone,geo.axes,loaded.inputs,
    geo.tail (by omega) (by omega),loaded.ptr.trans (congrArg Int.ofNat
      (U.family.image_location Z A.target (Nat.le_trans (Nat.le_add_left ..) fit.left)).symm),
    fit.sx,fit.exponent,fit.axis,bits,fun p hp => (ok p hp).1,fun p hp => (ok p hp).2.1,
    geo.targets⟩

end MSSC.RAM.Flow.ArchiveK
