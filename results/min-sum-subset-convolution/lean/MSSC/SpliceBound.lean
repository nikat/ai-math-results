import MSSC.SplicePeak
import MSSC.SpliceCost
import MSSC.SpliceRound

/-! A numerical certificate computed from the shapes and the actual
maps. It covers both the tensor kernel and the exact score computation. -/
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

def tensorWidth (n β J : Nat) := (n+β+2)^groupWidthDegree
  (combined w (Kron.factors Z.plan)).widthConstant (24*J+1) digit (axisExponent J)

def width :=
  (peak Z sheets ps β cap).log2 + 2 + capWidth n L K w + (4*n+7) +
    scoreWidth n β J (n+2*n+(ps.length.log2+1)) + tensorWidth Z n β J

def steps :=
  8*length Z sheets ps+1+roundCost n β J (n+β+7) cap (cost Z sheets ps β cap n)

local notation "H₀" => peak Z sheets ps β cap + 1
local notation "W₀" => width Z sheets ps β cap
local notation "T₀" => cost Z sheets ps β cap n

theorem end_addr : Addr (H₀) W₀ (peak Z sheets ps β cap) :=
  ⟨Nat.le_refl _,by unfold width; omega⟩

theorem fits (hs : 2 ≤ s)
    (parts : ∀ i, ∀ hi : i < J, (sheets i hi).family.parts = ps)
    (small : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ n)
    (ne : ps ≠ []) (le : cap ≤ 2^n) (i : Nat) (hi : i < J) :
    (U₀ i hi).Fits Z ps β J cap (H₀) W₀ F₀ D₀ B₀ X₀ (axisExponent J) := by
  obtain ⟨pow,l,r,c⟩ := caps (sheets i hi) (blocks _ hs)
    (show capWidth n L K w ≤ W₀ by unfold width; omega)
  have small' := mask (sheets i hi) (parts i hi) ne (fun p hp => small p hp i hi)
  refine ⟨parts i hi,Layout.left Z sheets ps i hi,Layout.right Z sheets ps i hi,?_,
    (end_addr Z sheets ps β cap).down (last_le Z sheets ps β cap i hi),exponent le,
    axis (sheets i hi) β small' (Nat.le_refl _),Nat.le_refl _,pow,l,r,c⟩
  change X₀ ≤ cursor Z (sheets i hi) β J cap X₀
  exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)

theorem ready (keys : ∀ p ∈ ps, (A.keys p).length = p.keys.length)
    (same : Z.T = L.T) (hs : 2 ≤ s)
    (parts : ∀ i, ∀ hi : i < J, (sheets i hi).family.parts = ps)
    (small : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ n)
    (ne : ps ≠ []) (le : cap ≤ 2^n) :
    ChunkK.Ready Z U₀ A ps β cap D F₀ D₀ B₀ X₀ (axisExponent J) (H₀) W₀ n T₀ := by
  refine ⟨same,hs,fits Z sheets ps β cap hs parts small ne le,?_,?_,?_,
    fun i hi => price_le_cost Z sheets ps β cap n i hi⟩
  · rw [file_length Z U₀ keys,extent_eq]
    exact Nat.le_of_eq (Layout.stop ..)
  · intro p hp i hi
    have := small p hp i hi
    unfold width
    omega
  · exact Nat.le_add_left ..

end MSSC.RAM.Flow.SpliceK
