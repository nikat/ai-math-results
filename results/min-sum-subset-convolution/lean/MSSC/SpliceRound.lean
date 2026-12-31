import MSSC.SpliceProcess
import MSSC.SpliceTape

/-! The tape is consumed exactly once. The low registers of the
pre-existing tables and all three arrays survive the full program. -/
namespace MSSC.RAM.Flow.SpliceK
open ArchiveK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK PanelK.Design
open RingK FoldK FuseK ScoreK BundleK

variable {n s r w K N digit β k cap J H W T t₀ d cut floor x b dir e i : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles} {f g h : Table n}
    {A : MountK.Plan n} {G : Part n → Nat} {v : Mem}
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)

def program (J : Nat) := Cmd.seq patch (ChunkK.round Z J)

variable (geo : Place A ps J d cut floor b x)
    (sites : ∀ y, floor ≤ y → ∀ i < J, ∀ p ∈ ps, A.Site p i J (ChunkK.storage n (A.keys p).length) y)
    (ready : ChunkK.Ready Z sheets A ps β cap d floor dir b x e H W t₀ T)
variable {u src : Nat} (bank : Banks ps J d cut G)
    (ok : InRange β k h) (uniform : Uniform ps ρ cap) (ne : ps ≠ []) (hj : 0 < J)
    (len : ps.length ≤ 2^u) (smallMap : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t₀)
    (width : scoreWidth n β J (t₀+2*n+u) ≤ W)

local notation "ws" => ChunkK.writes Z sheets A ps G β cap d b x dir

include geo sites ready bank ok uniform ne hj len smallMap width

theorem run_loaded {m s₀ : Mem}
    (ev : Eval H W patch s₀ m (8*(ws).length+1))
    (fixed : ChunkK.mounted Z sheets A ps G β cap d b x dir m = m)
    (inputs : AxisK.Prepared β k (trialBits n β J) f g h ρ m)
    (same : ∀ j, axisKept n j → m j = v j)
    (budget : ∀ i < J, movingCost ps β (trialBits n β J) i ≤ T) (far : Addr H W x) :
    ∃ t l, l ≤ 8*(ws).length+1+roundCost n β J (n+β+7) cap T ∧
      Eval H W (program Z J) s₀ t l ∧
      (∀ j, axisKept n j → t j = v j) ∧ 0 < t 60 ∧
      t 60 = (Covering.Bundle.factors β k f g h ps ρ cap J).prod ∧
      2 * MSSC.Cells.falseHits (ExactFilter.trial (residual β f g k h) (t 60).toNat) (active ps) ≤
        (active ps).length := by
  have ld := geo.load bank ready.endAt (denominator ps J cap) (J+1)
    (cap*(active ps).length) dir cap inputs
  unfold ChunkK.mounted ChunkK.writes at fixed
  rw [fixed] at ld
  obtain ⟨t,l,time,steps,fr,pos,ans,half⟩ :=
    process Z sheets geo sites ready bank ok uniform ne hj len smallMap width ld budget far
  refine ⟨t,_,Nat.add_le_add_left time _,ev.seq steps,?_,pos,ans,half⟩
  intro j hj
  have axis := geo.axes j hj
  refine (fr j axis.1 ?_ ?_ ?_).trans (same j hj) <;> unfold axisKept at hj <;> omega

theorem run_tape (sep : x < src) (far : Addr H W (src+2*(ws).length))
    (inputs : AxisK.Prepared β k (trialBits n β J) f g h ρ v)
    (z : v 2 = 0) (o : v 3 = 1) (ptr : v 11 = src) (rem : v 12 = (ws).length)
    (tape : QuotaK.Tape v src (SweepK.pairs ws))
    (budget : ∀ i < J, movingCost ps β (trialBits n β J) i ≤ T) :
    ∃ t l, l ≤ 8*(ws).length+1+roundCost n β J (n+β+7) cap T ∧
      Eval H W (program Z J) v t l ∧
      (∀ j, axisKept n j → t j = v j) ∧ 0 < t 60 ∧
      t 60 = (Covering.Bundle.factors β k f g h ps ρ cap J).prod ∧
      2 * MSSC.Cells.falseHits (ExactFilter.trial (residual β f g k h) (t 60).toNat) (active ps) ≤
        (active ps).length := by
  obtain ⟨m,ev,fixed,rd,same⟩ :=
    installed Z sheets geo sites ready bank ok uniform ne hj len smallMap width sep far inputs z o ptr rem tape
  exact run_loaded Z sheets geo sites ready bank ok uniform ne hj len smallMap width
    ev fixed rd same budget (far.down (by omega))

end MSSC.RAM.Flow.SpliceK
