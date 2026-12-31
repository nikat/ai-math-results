import MSSC.ArchiveRound

/-! Instantiate every split pointer by prefix sums. This variant
allocates a separate correction workspace for every split. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK PanelK.Design
open RingK FoldK FuseK ScoreK BundleK

variable {n s r w K N digit β k cap J H W T t₀ d cut floor x b dir e i : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles} {f g h : Table n}
    {A : MountK.Plan n} {G : Part n → Nat} {v : Mem}
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)

variable {u : Nat}

local notation "P" => layout ps d J cap
local notation "G₀" => gen ps d J

theorem allocated {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc ((program Z J).emit pc))
    (start : At H W pc (mounted Z sheets P ps G₀ β cap d b x dir v) state)
    (inputs : AxisK.Prepared β k (trialBits n β J) f g h ρ v)
    (ok : InRange β k h) (uniform : Uniform ps ρ cap) (ne : ps ≠ []) (hj : 0 < J)
    (len : ps.length ≤ 2^u) (smallMap : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t₀)
    (nd : ps.Nodup) (npos : 3 ≤ n) (low : 135*2^n+6 ≤ d) (next : limit ps d J cap ≤ b)
    (ready : Ready Z sheets P ps β cap d (limit ps d J cap) dir b x e H W t₀ T)
    (budget : ∀ i < J, movingCost ps β (trialBits n β J) i ≤ T)
    (width : scoreWidth n β J (t₀+2*n+u) ≤ W) (far : Addr H W x) :
    ∃ t l, let result := RAM.run prog state l
      At H W (pc+(program Z J).size) t result ∧
      l ≤ roundCost n β J (n+β+7) cap T ∧
      Exact.Preserve (region P ps J d (top ps d J) b x) (mounted Z sheets P ps G₀ β cap d b x dir v) t ∧
      0 < t 60 ∧ t 60 = (Covering.Bundle.factors β k f g h ps ρ cap J).prod ∧
      2 * MSSC.Cells.falseHits (ExactFilter.trial (residual β f g k h) (t 60).toNat) (active ps) ≤
        (active ps).length ∧ result.elapsed ≤ state.elapsed+l*W^2 ∧ RAM.space result ≤ H*W := by
  have geo := place ps d J (reserve J (quotaFor ps J cap)) nd npos low (x:=x) next
    (Nat.le_trans (Nat.le_add_right ..) ready.endAt)
  exact linked Z sheets code start inputs ok uniform ne hj len smallMap geo (banks ps d J nd)
    (fun _ high => reserve_site ps d J _ nd low high) ready budget width far

end MSSC.RAM.Flow.ArchiveK
