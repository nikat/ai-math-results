import MSSC.ArchiveCall

/-! The shared round depends on a family of compatible sheet designs.
The template and the patch for each individual stage are explicit. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK PanelK.Design
open RingK FoldK FuseK ScoreK BundleK

variable {n s r w K N digit β k cap J H W T t₀ d cut floor x b dir e i : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles} {f g h : Table n}
    {A : MountK.Plan n} {G : Part n → Nat} {v : Mem}
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)

def patches (A : MountK.Plan n) (ps : List (Part n)) (cap d x dir i : Nat) : Patch :=
  if hi : i < J then (sheets i hi).patch Z A ps J cap d x dir else []

def writes (A : MountK.Plan n) (ps : List (Part n)) (G : Part n → Nat)
    (β cap d b x dir : Nat) :=
  package A ps G J d b (denominator ps J cap) (J+1) (cap*(active ps).length) x dir β cap
    (patches Z sheets A ps cap d x dir)

structure Ready (A : MountK.Plan n) (ps : List (Part n)) (β cap d floor dir b x e H W t₀ T : Nat) :
    Prop where
  same : Z.T = L.T
  hs : 2 ≤ s
  fits : ∀ i, ∀ hi : i < J, (sheets i hi).Fits Z ps β J cap H W floor dir b x e
  endAt : b+(file b (entries (patches Z sheets A ps cap d x dir) J)).length ≤ x-10
  width : ∀ p ∈ ps, ∀ i < J, 2*n+2*(p.maps i).bits+7 ≤ W
  bits : (n+β+2)^groupWidthDegree (combined w (Kron.factors Z.plan)).widthConstant
    (24*J+1) digit e ≤ W
  charge : ∀ i, ∀ hi : i < J, (sheets i hi).price Z ps β J cap t₀ ≤ T

variable {Z sheets}

theorem Ready.prepared (ready : Ready Z sheets A ps β cap d floor dir b x e H W t₀ T)
    (geo : Place A ps J d cut floor b x)
    (loaded : Loaded A ps G J d b (denominator ps J cap) (J+1) (cap*(active ps).length)
      x dir β k cap (trialBits n β J) (patches Z sheets A ps cap d x dir) f g h ρ v)
    (tables : BundleK.Tables ps β k f g h (trialBits n β J) J H W (region A ps J d cut b x) v A.root)
    (ok : Uniform ps ρ cap)
    (sites : ∀ y, floor ≤ y → ∀ i < J, ∀ p ∈ ps, A.Site p i J (quotaFor ps J cap i) y) :
    MountK.prepared Z ps β k f g h ρ cap J H W T t₀ (region A ps J d cut b x) v := by
  intro i hi
  let U := sheets i hi
  have fit := ready.fits i hi
  have bot := (U.family.image_fit Z A.target U.z fit.left fit.right).1
  obtain ⟨a,call⟩ := geo.call loaded tables fit (sites _ bot i hi) hi ready.same ready.hs
    (by rw [patches,dite_eq_left hi]) ready.endAt (fun p hp => ready.width p hp i hi) ready.bits ok
  have quota : quotaFor ps J cap i = PayK.reportReserve J cap i (pool β k f g h ps i).cap := by
    rw [quotaFor,volume_eq β k f g h]
  rw [← quota]
  refine ⟨U.m,U.quota,U.design,U.p,U.split,U.family,A,d,x,a,b,U.z,U.family.imageBase Z dir,
    e,call,?_⟩
  rw [MountK.Plan.size,U.family.cells_size]
  exact ready.charge i hi

end MSSC.RAM.Flow.ArchiveK
