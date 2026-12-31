import MSSC.SpliceGeometry

/-! Input pairs are placed immediately above the permanent archive.
The stage expansions reuse that interval after startup. The required
peak is a maximum across stages and the initial tape. -/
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

def length := overhead ps J + extent Z sheets ps

def inputEnd := X₀+1+2*length Z sheets ps

def last (i : Nat) (hi : i < J) :=
  let U := U₀ i hi
  Series.limit U.design U.p i U.z

def peak :=
  (List.finRange J).foldr (fun i a => max (last Z sheets ps β cap i.val i.isLt) a)
    (inputEnd Z sheets ps)

theorem peak_le_iff {a : Nat} : peak Z sheets ps β cap ≤ a ↔
    inputEnd Z sheets ps ≤ a ∧ ∀ i, ∀ hi : i < J, last Z sheets ps β cap i hi ≤ a := by
  let f := fun i : Fin J => last Z sheets ps β cap i.val i.isLt
  have aux (xs : List (Fin J)) :
      xs.foldr (fun i z => max (f i) z) (inputEnd Z sheets ps) ≤ a ↔
        inputEnd Z sheets ps ≤ a ∧ ∀ i ∈ xs, f i ≤ a := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.foldr_cons,Nat.max_le,ih,List.forall_mem_cons]
      exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
  refine (aux (List.finRange J)).trans (and_congr_right fun _ => ?_)
  exact ⟨fun h i hi => h ⟨i,hi⟩ (List.mem_finRange _),fun h j _ => h j.val j.isLt⟩

theorem input_le : inputEnd Z sheets ps ≤ peak Z sheets ps β cap :=
  ((peak_le_iff Z sheets ps β cap).mp (Nat.le_refl _)).1

theorem last_le (i : Nat) (hi : i < J) :
    last Z sheets ps β cap i hi ≤ peak Z sheets ps β cap :=
  ((peak_le_iff Z sheets ps β cap).mp (Nat.le_refl _)).2 i hi

theorem input_le_triple : inputEnd Z sheets ps ≤ 3*X₀ := by
  have low := overhead_le_bottom ps D J (ChunkK.space J)
  have sep := Layout.next Z sheets ps
  have stop := Layout.stop Z sheets ps
  have := Nat.two_pow_pos n
  unfold Layout.floor Layout.d at sep
  unfold Layout.d at low
  unfold inputEnd length
  omega

end MSSC.RAM.Flow.SpliceK
