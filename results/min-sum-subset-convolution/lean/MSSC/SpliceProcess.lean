import MSSC.SpliceInstall

/-! A round evaluated directly from the loaded archive. The frame on
the input axes allows subsequent rounds to use the same values. -/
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
variable {u src : Nat} (bank : Banks ps J d cut G)
    (ok : InRange β k h) (uniform : Uniform ps ρ cap) (ne : ps ≠ []) (hj : 0 < J)
    (len : ps.length ≤ 2^u) (smallMap : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t₀)
    (width : scoreWidth n β J (t₀+2*n+u) ≤ W)

local notation "ws" => ChunkK.writes Z sheets A ps G β cap d b x dir

include geo sites ready bank ok uniform ne hj len smallMap width

theorem process
    (ld : Loaded A ps G J d b (denominator ps J cap) (J+1) (cap*(active ps).length)
      x dir β k cap (trialBits n β J) (ChunkK.patches Z sheets A ps cap d x dir) f g h ρ v)
    (budget : ∀ i < J, movingCost ps β (trialBits n β J) i ≤ T) (far : Addr H W x) :
    ∃ t l, l ≤ roundCost n β J (n+β+7) cap T ∧ Eval H W (ChunkK.round Z J) v t l ∧
      Exact.Preserve (region A ps J d cut b x) v t ∧ 0 < t 60 ∧
      t 60 = (Covering.Bundle.factors β k f g h ps ρ cap J).prod ∧
      2 * MSSC.Cells.falseHits (ExactFilter.trial (residual β f g k h) (t 60).toNat) (active ps) ≤
        (active ps).length := by
  have read := geo.tables bank ld.data ld.inputs (fun p hp => (uniform p hp).1)
    (fun p hp i hi => (sites floor (Nat.le_refl _) i hi p hp).gap) far
  have fixed := geo.fixed ld.ctrl
  have bits : AxisK.digits n β (trialBits n β J)+4 ≤ W := by
    unfold scoreWidth Exact.filterWidth at width
    unfold AxisK.digits
    unfold trialBits at width ⊢
    omega
  have pack := ChunkK.packets Z geo.npos ok.1 fixed.quiet uniform ne bits ready.width
    (ready.stages geo ld read uniform sites)
  refine ChunkK.selection_eval ps (dense:=SweepK.dense fun _ => Z.body)
    (Nat.le_trans (by decide : 1 ≤ 3) geo.npos) ok uniform ne hj len smallMap ?_
    (geo.directory ld.ctrl far) read budget pack
    width geo.lo (far.down ?_) ld.bound ld.size
  · rw [← denominator_eq]
    exact fixed
  have := geo.first
  have := geo.before
  have := geo.next
  have := geo.last
  omega

end MSSC.RAM.Flow.SpliceK
