import MSSC.ChunkRound
import MSSC.Parts

/-!
Assign three parts in every chunk of a given ternary count array.
Each colour is rounded independently, with simultaneous exact margins
over its chunks. Zipping the three allocations yields the local shapes.
-/
namespace MSSC.Covering

/-- Margins for one colour in outer, ordinary, mixed order. -/
def margins (i : Tint) (t : Triple) : ChunkRow :=
  (t.1.count i,t.2.1.count i,t.2.2.count i)

theorem chunkSize_margins (i : Tint) (t : Triple) :
    chunkSize (margins i t) = (tripleShape t).flatten.count i := by
  simp [chunkSize, margins, tripleShape, Nat.add_assoc]

private def colourRows (t : Triple) (qs : Shape) (i : Tint) : List ChunkRow :=
  let r := margins i t
  roundChunks r.1 r.2.1 r.2.2 (qs.map (List.count i))

private theorem colourRows_spec (t : Triple) (qs : Shape)
    (h : qs.flatten.Perm (tripleShape t).flatten) (i : Tint) :
    let r := margins i t
    ChunkRounding r.1 r.2.1 r.2.2 (qs.map (List.count i)) (colourRows t qs i) := by
  apply roundChunks_spec
  rw [← List.count_flatten, h.count_eq, ← chunkSize_margins]
  rfl

private def colours (a b c : Nat) : List Tint :=
  List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2

private def packRows (r : ChunkRow × ChunkRow × ChunkRow) : Triple :=
  (colours r.1.1 r.2.1.1 r.2.2.1,
   colours r.1.2.1 r.2.1.2.1 r.2.2.2.1,
   colours r.1.2.2 r.2.1.2.2 r.2.2.2.2)

/-- The three colour arrays have the input length whenever the margins
match. Their equal lengths exclude truncation by either zip. -/
def allocate (t : Triple) (qs : Shape) : List Triple :=
  let rs := colourRows t qs
  ((rs 0).zip ((rs 1).zip (rs 2))).map packRows

private theorem packed (r : ChunkRow × ChunkRow × ChunkRow) :
    margins 0 (packRows r) = r.1 ∧ margins 1 (packRows r) = r.2.1 ∧
      margins 2 (packRows r) = r.2.2 := by
  simp [margins, packRows, colours, List.count_replicate]

private theorem unpack (t : Triple) (qs : Shape)
    (h : qs.flatten.Perm (tripleShape t).flatten) (i : Tint) :
    (allocate t qs).map (margins i) = colourRows t qs i := by
  have length (j : Tint) : (colourRows t qs j).length = qs.length :=
    (colourRows_spec t qs h j).length.trans (List.length_map _)
  have same : ((colourRows t qs 1).zip (colourRows t qs 2)).length = qs.length := by
    simp only [List.length_zip, length, Nat.min_self]
  have a : (margins 0 ∘ packRows) = Prod.fst := funext fun r => (packed r).1
  have b : (margins 1 ∘ packRows) = Prod.fst ∘ Prod.snd := funext fun r => (packed r).2.1
  have c : (margins 2 ∘ packRows) = Prod.snd ∘ Prod.snd := funext fun r => (packed r).2.2
  simp only [allocate, List.map_map]
  have three : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases three with rfl|rfl|rfl
  · rw [a, List.map_fst_zip (by rw [length,same]; exact Nat.le_refl _)]
  · rw [b, ← List.map_map, List.map_snd_zip (by rw [same,length]; exact Nat.le_refl _),
      List.map_fst_zip (by rw [length,length]; exact Nat.le_refl _)]
  · rw [c, ← List.map_map, List.map_snd_zip (by rw [same,length]; exact Nat.le_refl _),
      List.map_snd_zip (by rw [length,length]; exact Nat.le_refl _)]

/-- Exact per-colour column sums and row sizes, with the first part
within one unit of its target share and both other parts within two. -/
theorem allocate_rounding (t : Triple) (qs : Shape)
    (h : qs.flatten.Perm (tripleShape t).flatten) (i : Tint) :
    ChunkRounding (t.1.count i) (t.2.1.count i) (t.2.2.count i)
      (qs.map (List.count i)) ((allocate t qs).map (margins i)) := by
  rw [unpack t qs h i]
  exact colourRows_spec t qs h i

theorem allocate_bounds (t : Triple) (qs : Shape)
    (h : qs.flatten.Perm (tripleShape t).flatten) (i : Tint)
    (u : Triple) (hu : u ∈ allocate t qs) :
    RowBounds (t.1.count i) (t.2.1.count i) (t.2.2.count i) (margins i u) :=
  (allocate_rounding t qs h i).bounds _ (List.mem_map_of_mem hu)

private theorem fits_of_counts (ts : List Triple) (qs : Shape)
    (sizes : ∀ i : Tint, (ts.map (margins i)).map chunkSize = qs.map (List.count i)) :
    FitsChunks ts qs := by
  induction ts generalizing qs with
  | nil =>
    cases qs with
    | nil => trivial
    | cons q qs => have := sizes 0; contradiction
  | cons t ts ih =>
    cases qs with
    | nil => have := sizes 0; contradiction
    | cons q qs =>
      simp only [List.map_cons, List.cons.injEq, chunkSize_margins] at sizes
      exact ⟨List.perm_iff_count.mpr fun i => (sizes i).1, ih qs fun i => (sizes i).2⟩

theorem allocate_spec (t : Triple) (qs : Shape) (h : qs.flatten.Perm (tripleShape t).flatten) :
    let ts := allocate t qs
    ts.length = qs.length ∧ FitsChunks ts qs ∧
      (mergeParts ts).1.Perm t.1 ∧ (mergeParts ts).2.1.Perm t.2.1 ∧
      (mergeParts ts).2.2.Perm t.2.2 := by
  have counts := allocate_rounding t qs h
  refine ⟨?_, fits_of_counts _ _ (fun i => (counts i).sizes), ?_, ?_, ?_⟩
  · simpa only [List.length_map] using (counts 0).length
  · apply List.perm_iff_count.mpr
    intro i
    unfold mergeParts
    rw [List.count_flatten,List.map_map,← (counts i).first,List.map_map]
    rfl
  · apply List.perm_iff_count.mpr
    intro i
    unfold mergeParts
    rw [List.count_flatten,List.map_map,← (counts i).second,List.map_map]
    rfl
  · apply List.perm_iff_count.mpr
    intro i
    unfold mergeParts
    rw [List.count_flatten,List.map_map,← (counts i).third,List.map_map]
    rfl

#guard allocate ([],[],[]) [] == []
#guard allocate ([],[],[]) [[],[]] == [([],[],[]),([],[],[])]
#guard allocate ([0,0],[1,2],[2]) [[0,1],[2,2,0]] == [([0],[1],[]),([0],[2],[2])]

end MSSC.Covering
