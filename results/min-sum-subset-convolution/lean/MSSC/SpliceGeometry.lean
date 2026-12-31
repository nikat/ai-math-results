import MSSC.SpliceCaps
import MSSC.SpliceLayout

/-! The power and mask bounds of a sheet follow from its layout and
one member of its family. Relocation changes no list lengths. -/
namespace MSSC.RAM.Flow.SpliceK
open ArchiveK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK PanelK.Design
open RingK FoldK FuseK ScoreK BundleK

variable {n s r w K N digit β k cap J H W T t₀ d cut floor x b dir e i : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles} {f g h : Table n}
    {A : MountK.Plan n} {G : Part n → Nat} {v : Mem}
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)

theorem blocks (U : Sheet n i K w L) (hs : 2 ≤ s) : U.m ≤ n := by
  have := U.design.layout.length
  have := Nat.le_mul_of_pos_right U.m (by omega : 0 < s)
  omega

theorem mask (U : Sheet n i K w L) (parts : U.family.parts = ps)
    (ne : ps ≠ []) (small : ∀ p ∈ ps, (p.maps i).bits ≤ n) :
    (U.p.stage i).D.bits ≤ n := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ps ne
  obtain ⟨_,common,_⟩ := U.family.shared p (parts.symm ▸ hp)
  rw [common.bits]
  exact small p hp

theorem exponent (le : cap ≤ 2^n) :
    min cap.log2 (bitWidth J cap*(i+1)) ≤ n := by
  apply Nat.le_trans (Nat.min_le_left ..)
  by_cases zero : cap = 0
  · simp [zero]
  have pos := Nat.two_pow_pos n
  exact Nat.le_of_lt_succ ((Nat.log2_lt zero).mpr (by rw [Nat.pow_succ]; omega))

def cursor (U : Sheet n i K w L) (β J cap x : Nat) :=
  let q := Sheet.power n β J cap i
  origin x digit q + 8*needed Z.plan w U.m q

def shift (U : Sheet n i K w L) (β J cap x : Nat) : Sheet n i K w L :=
  { U with z := cursor Z U β J cap x }

def placeAt (ps : List (Part n)) (β cap : Nat) (i : Nat) (hi : i < J) :=
  shift Z (sheets i hi) β J cap (Layout.x Z sheets ps)

theorem extent_eq : extent Z (placeAt Z sheets ps β cap) ps = extent Z sheets ps := rfl

theorem price_eq (hi : i < J) :
    ChunkK.price (placeAt Z sheets ps β cap i hi) Z ps β J cap t₀ =
      ChunkK.price (sheets i hi) Z ps β J cap t₀ := rfl

local notation "X₀" => Layout.x Z sheets ps
local notation "B₀" => Layout.b Z sheets ps
local notation "F₀" => Layout.floor ps J
local notation "D₀" => Layout.dir Z sheets ps
local notation "A₀" => plan ps (Layout.d n) J (ChunkK.space J)
local notation "G₀" => gen ps (Layout.d n) J

theorem file_end :
    B₀+(file B₀ (entries (ChunkK.patches Z (placeAt Z sheets ps β cap) A₀ ps cap
      (Layout.d n) X₀ D₀) J)).length ≤ X₀-10 := by
  rw [file_length Z _ (fun _ _ => rfl),extent_eq,Layout.stop]
  exact Nat.le_refl _

end MSSC.RAM.Flow.SpliceK
