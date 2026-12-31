import MSSC.DocketCore

/-! Run the selection round on one directory image per stage.
The images are computed from the quota lists of the compatible splits. -/
namespace MSSC.RAM.Flow.DocketK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK
open ScoreK BundleK

variable {n s r w K J digit β k cap rounds H W T t₀ d L : Nat}
    {A : Spec s r} {ps : List (Part n)} {ρ : Roles}
    {f g h : Table n} {R : Nat → Prop} {view : Mem}
    (Z : Engine (A.R*2^A.t) A.xs.length A.ys.length (A.R*A.zs.length) s r K J w digit)
    {root : Part n → Nat}

theorem linked {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc ((program Z rounds).emit pc)) (start : At H W pc view state)
    (posN : 3 ≤ n) (ok : InRange β k h) (uniform : Uniform ps ρ cap) (ne : ps ≠ []) (hj : 0 < rounds)
    (len : ps.length ≤ 2^L) (smallMap : ∀ p ∈ ps, ∀ i < rounds, (p.maps i).bits ≤ t₀)
    (fixed : Fixed (Exact.stable R) view d
      (Joint.common (genuine β k f g h ps ρ cap :: movers β k f g h ps rounds))
      (rounds+1) (genuine β k f g h ps ρ cap).cap)
    (table : Directory (Exact.stable R) view H W d (ps.map root))
    (stored : BundleK.Tables ps β k f g h (trialBits n β rounds) rounds H W (Exact.stable R) view root)
    (budget : ∀ i < rounds, movingCost ps β (trialBits n β rounds) i ≤ T)
    (build : prepared Z ps β k f g h ρ cap rounds H W T t₀ (Exact.stable R) view)
    (width : scoreWidth n β rounds (t₀+2*n+L) ≤ W) (low : 100 ≤ d) (far : Addr H W d)
    (bound : view 56 = ↑(n+β+7 : Nat)) (size : view 57 = cap) :
    ∃ u l, let result := RAM.run prog state l
      At H W (pc+(program Z rounds).size) u result ∧
      l ≤ roundCost n β rounds (n+β+7) cap T ∧ Exact.Preserve (Exact.stable R) view u ∧
      0 < u 60 ∧ u 60 = (Covering.Bundle.factors β k f g h ps ρ cap rounds).prod ∧
      2 * Cells.falseHits (ExactFilter.trial (residual β f g k h) (u 60).toNat) (active ps) ≤
        (active ps).length ∧ result.elapsed ≤ state.elapsed+l*W^2 ∧ RAM.space result ≤ H*W := by
  exact MosaicK.linked Z code start posN ok uniform ne hj len smallMap fixed table stored
    budget (stages_of_prepared Z build) width low far bound size

end MSSC.RAM.Flow.DocketK
