import MSSC.CutWords
import MSSC.TypeIndex
import MSSC.Families
import MSSC.Greedy

/-!
For each global histogram, a layout gives the part histograms and a
covering family of orders. Enumerating the product of the part types
in each order yields a concrete cover of the original legal cuts.
A cut can occur in multiple cells, so the occurrence count includes
the full multiplicity of the order family.
-/
namespace MSSC.Covering
open Mixed Cells

structure Layout (q : List Tint) where
  shape : Shape
  profile : q.Perm shape.flatten
  family : Family shape

/-- Enumerate all concatenations of words of the prescribed part types. -/
def placementWords : Shape → List (List Tint)
  | [] => [[]]
  | q :: qs => (typeWords q).flatMap fun u => (placementWords qs).map (u ++ ·)

theorem mem_placementWords {B : Shape} {w : List Tint} :
    w ∈ placementWords B ↔ Arranged B w := by
  induction B generalizing w with
  | nil => simp [placementWords,Arranged]
  | cons q qs ih =>
    simp only [placementWords, List.mem_flatMap, mem_typeWords, List.mem_map, ih, Arranged]
    constructor
    · rintro ⟨u,hu,v,hv,rfl⟩
      exact ⟨u,v,rfl,hu,hv⟩
    · rintro ⟨u,v,rfl,hu,hv⟩
      exact ⟨u,hu,v,hv,rfl⟩

theorem placementWords_length (B : Shape) : (placementWords B).length = partCount B := by
  induction B with
  | nil => rfl
  | cons q qs ih =>
    rw [placementWords, map_product_length, ih, partCount, classCount_eq]

/-- Restore coordinates in their original order. All lookups are in range
for a valid order and a placement of the required length. -/
def unorder (n : Nat) (p : List Nat) (y : List Tint) : Word n :=
  fun i => y[p.idxOf i.val]?.getD default

theorem unorder_readOrder {n : Nat} {p : List Nat}
    (hp : (List.range n).Perm p) (w : Word n) :
    unorder n p (readOrder p (List.ofFn w)) = w := by
  funext i
  have mem : i.val ∈ p := hp.mem_iff.mp (List.mem_range.mpr i.isLt)
  have idx := List.idxOf_lt_length_of_mem mem
  unfold unorder readOrder
  rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact idx),
    List.getElem_map, List.getElem_idxOf idx, List.getElem?_ofFn,
    dite_eq_left i.isLt]
  rfl

def cells (n : Nat) {q : List Tint} (layout : Layout q) : Groups (Cut n) :=
  layout.family.orders.map fun p =>
    (placementWords layout.shape).map fun y => decode (unorder n p y)

theorem cells_length (n : Nat) {q : List Tint} (layout : Layout q) :
    (cells n layout).length = layout.family.orders.length := List.length_map _

theorem cell_length {n : Nat} {q : List Tint} (layout : Layout q)
    (c : List (Cut n)) (h : c ∈ cells n layout) :
    c.length = partCount layout.shape := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rw [List.length_map, placementWords_length]

theorem cells_occurrences (n : Nat) {q : List Tint} (layout : Layout q) :
    (cells n layout).flatten.length =
      layout.family.orders.length * partCount layout.shape := by
  rw [List.length_flatten, List.map_congr_left (f := List.length)
    (g := fun _ => partCount layout.shape) (fun c h => cell_length layout c h),
    List.map_const', List.sum_replicate_nat, cells_length]

theorem cells_legal {n : Nat} {q : List Tint} (layout : Layout q)
    (c : List (Cut n)) (hc : c ∈ cells n layout) (x : Cut n) (hx : x ∈ c) :
    Legal x := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  exact legal_decode _

theorem cells_complete {n : Nat} {q : List Tint} (layout : Layout q)
    (x : Cut n) (hx : Legal x) (hq : (List.ofFn (encode x)).Perm q) :
    x ∈ (cells n layout).flatten := by
  let w := List.ofFn (encode x)
  have hw : w.Perm layout.shape.flatten := hq.trans layout.profile
  obtain ⟨p,hp,ok⟩ := layout.family.covers w hw
  have sl : layout.shape.flatten.length = n := hw.length_eq.symm.trans List.length_ofFn
  have valid : (List.range n).Perm p := by
    rw [← sl]
    exact layout.family.valid p hp
  refine List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
  refine List.mem_map.mpr ⟨_,mem_placementWords.mpr ok,?_⟩
  rw [show unorder n p (readOrder p w) = encode x from unorder_readOrder valid _,
      decode_encode hx]

def buildCover (n : Nat) (design : ∀ q : List Tint, Layout q) : Cover (@Legal n) where
  groups := (histograms n).flatMap fun q => cells n (design q)
  legal := by
    intro c hc x hx
    obtain ⟨q,_,hc⟩ := List.mem_flatMap.mp hc
    exact cells_legal (design q) c hc x hx
  complete := by
    intro x hx
    let w := List.ofFn (encode x)
    have len : w.length = n := List.length_ofFn
    have hq : canonical w ∈ histograms n := len ▸ canonical_mem w
    obtain ⟨c,hc,hit⟩ := List.mem_flatten.mp
      (cells_complete (design (canonical w)) x hx (canonical_perm w))
    exact List.mem_flatten.mpr ⟨c,List.mem_flatMap.mpr ⟨_,hq,hc⟩,hit⟩

theorem buildCover_length (n : Nat) (design : ∀ q : List Tint, Layout q) :
    (buildCover n design).groups.length =
      ((histograms n).map (fun q => (design q).family.orders.length)).sum := by
  simp only [buildCover, List.length_flatMap, cells_length]

theorem buildCover_occurrences (n : Nat) (design : ∀ q : List Tint, Layout q) :
    (buildCover n design).groups.flatten.length =
      ((histograms n).map (fun q =>
        (design q).family.orders.length * partCount (design q).shape)).sum := by
  unfold buildCover
  simp only
  induction histograms n with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons, List.flatten_append, List.length_append, cells_occurrences,
      ih, List.map_cons, List.sum_cons]

/-- All output minima are recovered on this actual family of cuts. The
list algorithm is an enumerative implementation, with no fast cost claim. -/
theorem cover_convolution {n : Nat} (design : ∀ q : List Tint, Layout q)
    (β : Nat) (f g : Table n) (hf : Bounded β f) (hg : Bounded β g) :
    Convolution f g (result β (Greedy.reportOnly β f g (buildCover n design))) :=
  Greedy.convolution β f g (buildCover n design) hf hg

end MSSC.Covering
