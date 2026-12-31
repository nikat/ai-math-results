import MSSC.ArchiveCore

/-! The original RAM command runs on the memory computed by one
flat archive. This is a theorem about the state after installation. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK PanelK.Design
open RingK FoldK FuseK ScoreK BundleK

variable {n s r w K N digit β k cap J H W T t₀ d cut floor x b dir e i : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles} {f g h : Table n}
    {A : MountK.Plan n} {G : Part n → Nat} {v : Mem}
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)

variable {u : Nat}

def mounted (A : MountK.Plan n) (ps : List (Part n)) (G : Part n → Nat)
    (β cap d b x dir : Nat) (v : Mem) :=
  MountK.install v (writes Z sheets A ps G β cap d b x dir)

theorem linked {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc ((program Z J).emit pc))
    (start : At H W pc (mounted Z sheets A ps G β cap d b x dir v) state)
    (inputs : AxisK.Prepared β k (trialBits n β J) f g h ρ v)
    (ok : InRange β k h) (uniform : Uniform ps ρ cap) (ne : ps ≠ []) (hj : 0 < J)
    (len : ps.length ≤ 2^u) (smallMap : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t₀)
    (geo : Place A ps J d cut floor b x) (bank : Banks ps J d cut G)
    (sites : ∀ y, floor ≤ y → ∀ i < J, ∀ p ∈ ps, A.Site p i J (quotaFor ps J cap i) y)
    (ready : Ready Z sheets A ps β cap d floor dir b x e H W t₀ T)
    (budget : ∀ i < J, movingCost ps β (trialBits n β J) i ≤ T)
    (width : scoreWidth n β J (t₀+2*n+u) ≤ W) (far : Addr H W x) :
    ∃ t l, let result := RAM.run prog state l
      At H W (pc+(program Z J).size) t result ∧
      l ≤ roundCost n β J (n+β+7) cap T ∧
      Exact.Preserve (region A ps J d cut b x) (mounted Z sheets A ps G β cap d b x dir v) t ∧
      0 < t 60 ∧ t 60 = (Covering.Bundle.factors β k f g h ps ρ cap J).prod ∧
      2 * MSSC.Cells.falseHits (ExactFilter.trial (residual β f g k h) (t 60).toNat) (active ps) ≤
        (active ps).length ∧ result.elapsed ≤ state.elapsed+l*W^2 ∧ RAM.space result ≤ H*W := by
  have ld := geo.load bank ready.endAt (denominator ps J cap) (J+1)
    (cap*(active ps).length) dir cap inputs
  have read := geo.tables bank ld.data ld.inputs (fun p hp => (uniform p hp).1)
    (fun p hp i hi => (sites floor (Nat.le_refl _) i hi p hp).gap) far
  have fixed := geo.fixed ld.ctrl
  refine MountK.linked Z code start geo.npos ok uniform ne hj len smallMap ?_
    (geo.directory ld.ctrl far) read budget (ready.prepared geo ld read uniform sites)
    width geo.lo (far.down ?_) ld.bound ld.size
  · rw [← denominator_eq]
    exact fixed
  have := geo.first
  have := geo.before
  have := geo.next
  have := geo.last
  omega

end MSSC.RAM.Flow.ArchiveK
