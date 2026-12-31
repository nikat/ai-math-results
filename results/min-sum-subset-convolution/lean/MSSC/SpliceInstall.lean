import MSSC.SplicePatches
import MSSC.SpliceWidth
import MSSC.SpliceWrite

/-! Realize the archive overlay by consuming a contiguous input tape.
After patching, the same overlay is the identity on the resulting memory. -/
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

theorem safe (sep : x < src) (far : Addr H W (src+2*(ws).length)) :
    ∀ a ∈ ws, 16 ≤ a.1 ∧ a.1 < src ∧ Data W (a.2 : Int) := by
  obtain ⟨dd,dm,dc,bound,size⟩ := scalars ok uniform ne hj len smallMap width
  have right := (ready.fits 0 hj).right
  have check := package_fit geo bank (far.down (j:=x) (by omega)) hj ready.width
    (fun p hp => (uniform p hp).2.1) dd dm dc (patches_fit Z sheets geo sites ready)
    ready.endAt (dir:=dir) (by omega) bound size
  intro a ha
  obtain ⟨lo,hi,fit⟩ := check a ha
  exact ⟨lo,Nat.lt_of_le_of_lt hi sep,fit⟩

theorem installed (sep : x < src) (far : Addr H W (src+2*(ws).length))
    (inputs : AxisK.Prepared β k (trialBits n β J) f g h ρ v)
    (z : v 2 = 0) (o : v 3 = 1) (ptr : v 11 = src) (rem : v 12 = (ws).length)
    (tape : QuotaK.Tape v src (SweepK.pairs ws)) :
    ∃ m, Eval H W patch v m (8*(ws).length+1) ∧
      ChunkK.mounted Z sheets A ps G β cap d b x dir m = m ∧
      AxisK.Prepared β k (trialBits n β J) f g h ρ m ∧
      ∀ j, axisKept n j → m j = v j := by
  have := geo.lo
  have := geo.first
  have := geo.before
  have := geo.next
  have := geo.last
  obtain ⟨m,ev,done,off⟩ := patch_eval z o ptr rem tape (by omega) far
    (safe Z sheets geo sites ready bank ok uniform ne hj len smallMap width sep far)
    (geo.package_nd bank ready.endAt _ _ _ _ _ _)
  have keep : ∀ j, axisKept n j → m j = v j := by
    intro j hj
    exact off j (by unfold axisKept at hj; omega)
      (geo.package_off bank ready.endAt _ _ _ _ _ _ hj)
  exact ⟨m,ev,done,prepared_transfer (by have := geo.npos; omega) inputs keep,keep⟩

end MSSC.RAM.Flow.SpliceK
