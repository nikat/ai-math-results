import MSSC.PackTrial

/-! A whole round on the RAM with a fixed dense implementation.
No premise here refers to execution of a supplied reader. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering Covering.Bundle Kron FuseK DonorK GridK RingK FoldK CollectK

variable {n m t u v b c s r d w K L β k q H W V i x : Nat}
    {f g h : Table n} {ρ : Roles} {st : Mem}

variable {J M e j E digit dir rem : Nat} {R : Nat → Prop}

open ExactFilter Mixed
variable {cap rounds T t₀ : Nat} {view : Mem} {ps : List (Part n)}
  (Z : ScaledEngine u v b c s r K J w digit)

open ScoreK BundleK

def scaledRound (rounds : Nat) := SweepK.round rounds (fun _ => Z.body)

variable {root : Part n → Nat}

theorem scaled_linked {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc ((scaledRound Z rounds).emit pc)) (start : At H W pc view state)
    (posN : 3 ≤ n) (ok : InRange β k h) (uniform : Uniform ps ρ cap) (ne : ps ≠ []) (hj : 0 < rounds)
    (len : ps.length ≤ 2^L) (smallMap : ∀ p ∈ ps, ∀ i < rounds, (p.maps i).bits ≤ t₀)
    (fixed : Fixed (Exact.stable R) view d
      (Joint.common (genuine β k f g h ps ρ cap :: movers β k f g h ps rounds))
      (rounds+1) (genuine β k f g h ps ρ cap).cap)
    (table : Directory (Exact.stable R) view H W d (ps.map root))
    (stored : BundleK.Tables ps β k f g h (trialBits n β rounds) rounds H W (Exact.stable R) view root)
    (budget : ∀ i < rounds, movingCost ps β (trialBits n β rounds) i ≤ T)
    (build : scaledStages Z ps β k f g h ρ cap rounds H W T t₀ (Exact.stable R) view)
    (width : scoreWidth n β rounds (t₀+2*n+L) ≤ W) (low : 100 ≤ d) (far : Addr H W d)
    (bound : view 56 = ↑(n+β+7 : Nat)) (size : view 57 = cap) :
    ∃ u l, let result := RAM.run prog state l
      At H W (pc+(scaledRound Z rounds).size) u result ∧
      l ≤ roundCost n β rounds (n+β+7) cap T ∧ Exact.Preserve (Exact.stable R) view u ∧
      0 < u 60 ∧ u 60 = (Covering.Bundle.factors β k f g h ps ρ cap rounds).prod ∧
      2 * Cells.falseHits (ExactFilter.trial (residual β f g k h) (u 60).toNat) (active ps) ≤
        (active ps).length ∧ result.elapsed ≤ state.elapsed+l*W^2 ∧ RAM.space result ≤ H*W := by
  apply SweepK.linked ps code start (by omega) ok uniform ne hj len smallMap fixed table
    stored budget _ width low far bound size
  apply scaled_pipeline Z posN ok.1 (uniform.capacity_le ne) _ build
  unfold scoreWidth Exact.filterWidth trialBits at width
  unfold AxisK.digits trialBits
  omega

end MSSC.RAM.Flow.MosaicK
