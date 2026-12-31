import MSSC.SpliceField

/-! One uniform tape-to-modulus command. The tensor representation
and the number of filter stages fix the program before the input is
chosen. The theorem charges every step from the first tape load. -/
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
local notation "A₀" => keyedPlan fieldTag ps (Layout.d n) J (ChunkK.space J)
local notation "G₀" => keyedGen fieldTag ps (Layout.d n) J
local notation "U₀" => placeAt Z sheets ps β cap
local notation "D" => Layout.d n
local notation "H₀" => peak Z sheets ps β cap + 1
local notation "W₀" => width Z sheets ps β cap
local notation "T₀" => cost Z sheets ps β cap n

local notation "S₀" => steps Z sheets ps β cap
local notation "Y₀" => peak Z sheets ps β cap
local notation "R₀" => payload Z sheets ps β cap A₀ G₀

theorem linked {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc ((program Z J).emit pc))
    (atStart : At (H₀) W₀ pc (start Z sheets ps β cap v) state)
    (ok : InRange β k h) (uniform : Uniform ps ρ cap) (hj : 0 < J)
    (same : Z.T = L.T) (hs : 2 ≤ s)
    (parts : ∀ i, ∀ hi : i < J, (sheets i hi).family.parts = ps)
    (small : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ n)
    (ne : ps ≠ [])
    (npos : 3 ≤ n) (nd : (ps.map fieldTag).Nodup)
    (inputs : AxisK.Prepared β k (trialBits n β J) f g h ρ v) :
    ∃ t l, let u := RAM.run prog state l
      let trial := ExactFilter.trial (residual β f g k h) (t 60).toNat
      At (H₀) W₀ (pc+(program Z J).size) t u ∧ l ≤ S₀ ∧
      AxisK.Prepared β k (trialBits n β J) f g h ρ t ∧
      0 < t 60 ∧ t 60 = (Covering.Bundle.factors β k f g h ps ρ cap J).prod ∧
      (t 60).toNat ≤ (n+β+2)^(24*J+1)*2^n ∧
      2*MSSC.Cells.falseHits trial (active ps) ≤ (active ps).length ∧
      2*keyCount (ps.map (updatedPart trial)) ≤ keyCount ps ∧
      u.elapsed ≤ state.elapsed+l*(W₀)^2 ∧ RAM.space u ≤ (H₀)*(W₀) := by
  obtain ⟨t,l,le,ev,fr,pos,ans,half⟩ :=
    start_eval Z sheets ps β cap ok uniform hj same hs parts small ne npos nd inputs
  obtain ⟨done,time,mem⟩ := ev.cost code atStart
  have bd := ExactFilter.modulus_bound (shiftedInputForm β f g k h ρ)
    (Covering.Bundle.ready β k f g h ps ok uniform ne hj) (uniform.capacity_le ne)
    (β:=β) (by omega)
  refine ⟨t,l,done,le,prepared_transfer (by omega) inputs fr,pos,ans,?_,half,
    keyCount_half ps _ half,time,mem⟩
  rw [ans,Int.toNat_natCast]
  exact bd.2.2

end MSSC.RAM.Flow.SpliceK
