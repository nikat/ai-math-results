import MSSC.ChunkTemplate
import MSSC.ChunkTotal
import MSSC.ArchiveLinked

/-! Install a zero-reserve patch. The larger, split-specific space
is checked independently of the values present in the patch. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK PanelK.Design
open RingK FoldK FuseK ScoreK BundleK ArchiveK

variable {n s r w K N digit β k cap J H W d cut floor x b dir e i : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles} {f g h : Table n}
    {A : MountK.Plan n} {G : Part n → Nat} {v : Mem}
    {Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit}
    {U : Sheet n i K w L} {D M C : Nat} {R : Nat → Patch}

def patch (U : Sheet n i K w L)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (A : MountK.Plan n) (ps : List (Part n)) (J _cap d x dir : Nat) : Patch :=
  let base := U.family.imageBase Z dir
  A.state ps i J 0 d x (U.family.allTasks Series.emptyPorts).length
    base (U.family.cells Z A.target U.z base)

theorem site_zero {p : Part n} {base : Nat}
    (place : A.Site p i J (storage n (A.keys p).length) base) :
    A.Site p i J 0 base := by
  refine ⟨place.keys,place.low,place.mid,Nat.le_trans ?_ place.room,place.endAt⟩
  unfold PayK.reservedLimit PayK.payLimit
  omega

variable (geo : Place A ps J d cut floor b x)
    (loaded : Loaded A ps G J d b D M C x dir β k cap (trialBits n β J) R f g h ρ v)
    (tables : BundleK.Tables ps β k f g h (trialBits n β J) J H W (region A ps J d cut b x) v A.root)
    (fit : U.Fits Z ps β J cap H W floor dir b x e)
    (sites : ∀ p ∈ ps, A.Site p i J (storage n (A.keys p).length) (U.family.imageBase Z dir))

include geo fit sites in
theorem bounds (width : ∀ p ∈ ps, 2*n+2*(p.maps i).bits+7 ≤ W) :
    U.family.Bounds Z A.target U.z (U.family.imageBase Z dir) H W x := by
  have := geo.before
  have := geo.first
  have := geo.start
  have := geo.last
  obtain ⟨left,right⟩ := U.family.image_fit Z A.target U.z fit.left fit.right
  refine ⟨by omega,by omega,fit.out,fit.far,fit.powerFit,?_,?_,fit.capL,fit.capR,fit.capC⟩
  · rw [fit.parts]; exact width
  · rw [fit.parts]; exact fun p hp => (sites p hp).slot_lt

include geo fit sites loaded tables in
theorem call (hi : i < J) (same : Z.T = L.T) (hs : 2 ≤ s)
    (state : R i = patch U Z A ps J cap d x dir)
    (endAt : b+(file b (entries R J)).length ≤ x-10)
    (width : ∀ p ∈ ps, 2*n+2*(p.maps i).bits+7 ≤ W)
    (bits : (n+β+2)^groupWidthDegree (combined w (Kron.factors Z.plan)).widthConstant
      (24*J+1) digit e ≤ W)
    (ok : Uniform ps ρ cap) :
    ∃ a, A.Stage U.family Z ps β k (trialBits n β J) (J-1-i) J 0 H W
      d x a b U.z (U.family.imageBase Z dir) (24*J+1) (min cap.log2 (bitWidth J cap*(i+1))) e
      f g h ρ (region A ps J d cut b x) v := by
  have bound := bounds geo fit sites width
  have setup := geo.setup hi (fun p hp => site_zero (sites p hp))
    loaded.ctrl tables loaded.data bound.last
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

end MSSC.RAM.Flow.ChunkK
