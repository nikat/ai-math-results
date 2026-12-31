import MSSC.SpliceBound

/-! Bounds for the tape-to-modulus program. The caller supplies the
tape and the axes. All stage addresses and budgets are internal. -/
namespace MSSC.RAM.Flow.SpliceK
open ArchiveK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK PanelK.Design
open RingK FoldK FuseK ScoreK BundleK

variable {n s r w K N digit β k cap J H W T t₀ d cut floor x b dir e i : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles} {f g h : Table n}
    {A : MountK.Plan n} {G : Part n → Nat} {v : Mem}
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)

variable (ps : List (Part n)) (β cap : Nat)

local notation "X₀" => Layout.x Z sheets ps
local notation "B₀" => Layout.b Z sheets ps
local notation "F₀" => Layout.floor ps J
local notation "D₀" => Layout.dir Z sheets ps
local notation "A₀" => plan ps (Layout.d n) J (ChunkK.space J)
local notation "G₀" => gen ps (Layout.d n) J
local notation "U₀" => placeAt Z sheets ps β cap
local notation "D" => Layout.d n
local notation "H₀" => peak Z sheets ps β cap + 1
local notation "W₀" => width Z sheets ps β cap
local notation "T₀" => cost Z sheets ps β cap n

def payload (A : MountK.Plan n) (G : Part n → Nat) :=
  ChunkK.writes Z U₀ A ps G β cap D B₀ X₀ D₀

local notation "R₀" => payload Z sheets ps β cap A G
local notation "S₀" => steps Z sheets ps β cap
local notation "Y₀" => peak Z sheets ps β cap

theorem payload_length (keys : ∀ p ∈ ps, (A.keys p).length = p.keys.length) :
    (R₀).length = length Z sheets ps := by
  rw [payload,writes_length Z _ keys,extent_eq]
  rfl

structure Packed (A : MountK.Plan n) (G : Part n → Nat) (v : Mem) : Prop where
  zero : v 2 = 0
  one : v 3 = 1
  ptr : v 11 = ↑(X₀+1 : Nat)
  rem : v 12 = ↑(length Z sheets ps)
  data : QuotaK.Tape v (X₀+1) (SweepK.pairs (payload Z sheets ps β cap A G))

theorem evaluate
    (ok : InRange β k h) (uniform : Uniform ps ρ cap) (hj : 0 < J)
    (same : Z.T = L.T) (hs : 2 ≤ s)
    (parts : ∀ i, ∀ hi : i < J, (sheets i hi).family.parts = ps)
    (small : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ n)
    (ne : ps ≠ [])
    (keys : ∀ p ∈ ps, (A.keys p).length = p.keys.length)
    (geo : Place A ps J D cut F₀ B₀ X₀)
    (bank : Banks ps J D cut G)
    (sites : ∀ y, F₀ ≤ y → ∀ i < J, ∀ p ∈ ps, A.Site p i J (ChunkK.storage n (A.keys p).length) y)
    (inputs : AxisK.Prepared β k (trialBits n β J) f g h ρ v)
    (packed : Packed Z sheets ps β cap A G v) :
    ∃ t l, l ≤ S₀ ∧ Eval (H₀) W₀ (program Z J) v t l ∧
      (∀ j, axisKept n j → t j = v j) ∧ 0 < t 60 ∧
      t 60 = (Covering.Bundle.factors β k f g h ps ρ cap J).prod ∧
      2 * MSSC.Cells.falseHits (ExactFilter.trial (residual β f g k h) (t 60).toNat) (active ps) ≤
        (active ps).length := by
  have setup := ready Z sheets ps β cap keys same hs parts small ne (uniform.capacity_le ne)
  have size := payload_length (G:=G) Z sheets ps β cap keys
  have upper : Addr (H₀) W₀ (X₀+1+2*(R₀).length) := by
    rw [size]
    exact (end_addr Z sheets ps β cap).down (input_le Z sheets ps β cap)
  have rem : v 12 = ↑(R₀).length := by rw [size,packed.rem]
  have score : scoreWidth n β J (n+2*n+(ps.length.log2+1)) ≤ W₀ := by
    unfold width
    omega
  obtain ⟨t,l,le,ev,fr,pos,ans,half⟩ :=
    run_tape Z U₀ geo sites setup bank ok uniform ne hj (Nat.le_of_lt Nat.lt_log2_self)
      small score (Nat.lt_succ_self _) upper inputs packed.zero packed.one packed.ptr rem
      packed.data (moving_le_cost Z sheets ps β cap n)
  refine ⟨t,l,?_,ev,fr,pos,ans,half⟩
  unfold steps
  rw [←size]
  exact le

end MSSC.RAM.Flow.SpliceK
