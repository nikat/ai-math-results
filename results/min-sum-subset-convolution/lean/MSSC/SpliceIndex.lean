import MSSC.ChunkLinked

/-! Address lookup uses equality of natural tags only. On listed splits
the tagged lookup agrees with the abstract prefix sums, so the same
generator and packet intervals witness all placement obligations. -/
namespace MSSC.RAM.Flow.SpliceK
open Covering Covering.Bundle ArchiveK

variable {n : Nat} (tag : Part n → Nat) (ps : List (Part n)) (d J : Nat)
    (space : Part n → Nat) {p : Part n}

def keyedPosition (width : Part n → Nat) (start : Nat) (p : Part n) :=
  positionAt width start ps ((ps.map tag).idxOf (tag p))

def keyedGen : Part n → Nat :=
  keyedPosition tag ps (fun p => (bases p J).length) (d+1+ps.length)

def keyedPlan : MountK.Plan n :=
  let start := keyedPosition tag ps (blockWidth J space) (top ps d J)
  let work := fun p => start p+2*p.keys.length+8
  { keys := fun p => p.keys
    pt := start
    work := work
    root := fun p => work p+space p+ScoreK.offset J+3 }

theorem tag_nodup (separated : (ps.map tag).Nodup) : ps.Nodup :=
  (List.pairwise_map.mp separated).imp (fun h eq => h (congrArg tag eq))

theorem keyed_position (width : Part n → Nat) (start : Nat)
    (separated : (ps.map tag).Nodup) (hp : p ∈ ps) :
    keyedPosition tag ps width start p = position width start ps p := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
  have idx := separated.idxOf_getElem j (by rwa [List.length_map])
  rw [List.getElem_map] at idx
  rw [keyedPosition,idx,position_at _ _ _ (tag_nodup tag ps separated)]

theorem keyed_gen (separated : (ps.map tag).Nodup) (hp : p ∈ ps) :
    keyedGen tag ps d J p = gen ps d J p :=
  keyed_position tag ps _ _ separated hp

local notation "P" => keyedPlan tag ps d J space
local notation "Q" => plan ps d J space

theorem keyed_keys (p : Part n) : (P).keys p = (Q).keys p := rfl

theorem keyed_pt (separated : (ps.map tag).Nodup) (hp : p ∈ ps) :
    (P).pt p = (Q).pt p :=
  keyed_position tag ps _ _ separated hp

theorem keyed_work (separated : (ps.map tag).Nodup) (hp : p ∈ ps) :
    (P).work p = (Q).work p := by
  change (P).pt p+2*p.keys.length+8 = (Q).pt p+2*p.keys.length+8
  rw [keyed_pt tag ps d J space separated hp]

theorem keyed_root (separated : (ps.map tag).Nodup) (hp : p ∈ ps) :
    (P).root p = (Q).root p := by
  change (P).work p+space p+ScoreK.offset J+3 = (Q).work p+space p+ScoreK.offset J+3
  rw [keyed_work tag ps d J space separated hp]

theorem keyed_setup (separated : (ps.map tag).Nodup) (hp : p ∈ ps) :
    (P).setup p J = (Q).setup p J := by
  unfold MountK.Plan.setup
  rw [keyed_root tag ps d J space separated hp]

theorem keyed_banks (separated : (ps.map tag).Nodup) :
    Banks ps J d (top ps d J) (keyedGen tag ps d J) := by
  have src := banks ps d J (tag_nodup tag ps separated)
  refine ⟨?_,?_⟩
  · intro p hp
    rw [keyed_gen tag ps d J separated hp]
    exact src.span p hp
  · apply src.order.imp_of_mem
    intro p q hp hq le
    rw [keyed_gen tag ps d J separated hp,keyed_gen tag ps d J separated hq]
    exact le

theorem keyed_place {b x : Nat} (separated : (ps.map tag).Nodup)
    (npos : 3 ≤ n) (start : 135*2^n+6 ≤ d) (next : bottom ps d J space ≤ b)
    (last : b ≤ x-10) :
    Place (P) ps J d (top ps d J) (bottom ps d J space) b x := by
  have src := place ps d J space (tag_nodup tag ps separated) npos start next last
  have pt {p} (hp : p ∈ ps) := keyed_pt tag ps d J space separated hp
  have work {p} (hp : p ∈ ps) := keyed_work tag ps d J space separated hp
  have root {p} (hp : p ∈ ps) := keyed_root tag ps d J space separated hp
  refine ⟨npos,start,src.first,src.before,next,last,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    rw [pt hp]
    exact src.index p hp
  · intro p hp
    rw [pt hp,work hp]
    exact src.room p hp
  · intro p hp
    rw [work hp,keyed_setup tag ps d J space separated hp]
    exact src.mid p hp
  · intro p hp
    rw [root hp]
    exact src.low p hp
  · intro p hp
    rw [root hp]
    exact src.high p hp
  · apply src.order.imp_of_mem
    intro p q hp hq le
    rw [root hp,pt hq]
    exact le

theorem keyed_site {base : Nat} (separated : (ps.map tag).Nodup)
    (start : 135*2^n+6 ≤ d) (high : bottom ps d J (ChunkK.space J) ≤ base) :
    ∀ i < J, ∀ p ∈ ps,
      (keyedPlan tag ps d J (ChunkK.space J)).Site p i J (ChunkK.storage n p.keys.length) base := by
  intro i hi p hp
  have src := ChunkK.site ps d J (tag_nodup tag ps separated) start high i hi p hp
  refine ⟨.refl _,?_,Nat.le_refl _,?_,?_⟩
  · rw [keyed_pt tag ps d J _ separated hp]
    exact src.low
  · rw [keyed_work tag ps d J _ separated hp,keyed_setup tag ps d J _ separated hp]
    exact src.room
  · rw [keyed_root tag ps d J _ separated hp]
    exact src.endAt

end MSSC.RAM.Flow.SpliceK
