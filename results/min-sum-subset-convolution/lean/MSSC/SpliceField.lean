import MSSC.SpliceEval
import MSSC.SpliceKey
import MSSC.SpliceIndex

/-! A computable serialization with pointers found using the n-bit
mask of each split. Its initial memory still requires materialization. -/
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

def tape := R₀

def start (v : Mem) := init v (X₀+1) (tape Z sheets ps β cap)

theorem tape_length : (tape Z sheets ps β cap).length = length Z sheets ps :=
  payload_length Z sheets ps β cap (fun _ _ => rfl)

theorem keyed_eval
    (ok : InRange β k h) (uniform : Uniform ps ρ cap) (hj : 0 < J)
    (same : Z.T = L.T) (hs : 2 ≤ s)
    (parts : ∀ i, ∀ hi : i < J, (sheets i hi).family.parts = ps)
    (small : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ n)
    (ne : ps ≠ [])
    (npos : 3 ≤ n) (nd : (ps.map fieldTag).Nodup)
    (inputs : AxisK.Prepared β k (trialBits n β J) f g h ρ v)
    (packed : Packed Z sheets ps β cap A₀ G₀ v) :
    ∃ t l, l ≤ S₀ ∧ Eval (H₀) W₀ (program Z J) v t l ∧
      (∀ j, axisKept n j → t j = v j) ∧ 0 < t 60 ∧
      t 60 = (Covering.Bundle.factors β k f g h ps ρ cap J).prod ∧
      2 * MSSC.Cells.falseHits (ExactFilter.trial (residual β f g k h) (t 60).toNat) (active ps) ≤
        (active ps).length := by
  have last : B₀ ≤ X₀-10 :=
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq (Layout.stop ..))
  have first : 135*2^n+6 ≤ D := Nat.le_refl _
  have geo := keyed_place fieldTag ps D J (ChunkK.space J) nd npos first
    (Layout.next Z sheets ps) last
  exact evaluate Z sheets ps β cap ok uniform hj same hs parts small ne
    (fun _ _ => rfl) geo (keyed_banks fieldTag ps D J nd)
    (fun _ high => keyed_site fieldTag ps D J nd first high) inputs packed

theorem unpack (npos : 3 ≤ n)
    (inputs : AxisK.Prepared β k (trialBits n β J) f g h ρ v) :
    let u := start Z sheets ps β cap v
    Packed Z sheets ps β cap A₀ G₀ u ∧
    AxisK.Prepared β k (trialBits n β J) f g h ρ u ∧ ∀ j, axisKept n j → u j = v j := by
  have high : 135*2^n+6 ≤ X₀ := by
    have h := Layout.next Z sheets ps
    unfold Layout.floor ArchiveK.bottom ArchiveK.top Layout.d at h
    unfold Layout.x
    omega
  have big := Nat.two_pow_pos n
  have below (j : Nat) (hj : axisKept n j) : j < X₀+1 := by unfold axisKept at hj; omega
  obtain ⟨z,o,ptr,len⟩ := init_regs v (X₀+1) (tape Z sheets ps β cap) (by omega)
  rw [tape_length] at len
  refine ⟨⟨z,o,ptr,len,init_tape ..⟩,init_prepared _ _ _ (by omega) inputs below,?_⟩
  intro j hj
  exact init_keep _ _ _ j (by unfold axisKept at hj; omega) (.inl (below j hj))

theorem start_eval
    (ok : InRange β k h) (uniform : Uniform ps ρ cap) (hj : 0 < J)
    (same : Z.T = L.T) (hs : 2 ≤ s)
    (parts : ∀ i, ∀ hi : i < J, (sheets i hi).family.parts = ps)
    (small : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ n)
    (ne : ps ≠ [])
    (npos : 3 ≤ n) (nd : (ps.map fieldTag).Nodup)
    (inputs : AxisK.Prepared β k (trialBits n β J) f g h ρ v) :
    ∃ t l, l ≤ S₀ ∧ Eval (H₀) W₀ (program Z J) (start Z sheets ps β cap v) t l ∧
      (∀ j, axisKept n j → t j = v j) ∧ 0 < t 60 ∧
      t 60 = (Covering.Bundle.factors β k f g h ps ρ cap J).prod ∧
      2 * MSSC.Cells.falseHits (ExactFilter.trial (residual β f g k h) (t 60).toNat) (active ps) ≤
        (active ps).length := by
  obtain ⟨packed,rd,keep⟩ := unpack Z sheets ps β cap npos inputs
  obtain ⟨t,l,le,ev,fr,rest⟩ :=
    keyed_eval Z sheets ps β cap ok uniform hj same hs parts small ne npos nd rd packed
  exact ⟨t,l,le,ev,fun j hj => (fr j hj).trans (keep j hj),rest⟩

end MSSC.RAM.Flow.SpliceK
