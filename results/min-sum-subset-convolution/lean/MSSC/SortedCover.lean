import MSSC.PairedCells
import MSSC.CoverLower
import MSSC.RoleOrder
import MSSC.NearCover

/-!
Form the cells of each type after sorting the roles. The input histograms
are in the original colour convention. The layout uses the reordered
convention. Restore the original colours and coordinates before decoding
a cut. Different orders can cover the same cut.
-/
namespace MSSC.Covering
open Mixed Cells

def orderedType (q : List Tint) := q.map (sortRoles q).tof

abbrev Design := ∀ q : List Tint, Layout (orderedType q)

def restore (n : Nat) (r : Roles) (p : List Nat) (w : List Tint) : Cut n :=
  decode (fun i => r.inv (unorder n p w i))

def orderedCells (n : Nat) (q : List Tint) (D : Layout (orderedType q)) :
    Groups (Cut n) :=
  D.family.orders.flatMap fun p =>
    (pairedCells D.shape).map fun c => c.map (restore n (sortRoles q) p)

theorem orderedCells_length (n : Nat) (q : List Tint) (D : Layout (orderedType q)) :
    (orderedCells n q D).length = D.family.orders.length * numCells D.shape := by
  rw [orderedCells,map_product_length,pairedCells_length]

variable {n : Nat} {q : List Tint} {D : Layout (orderedType q)}

theorem orderedCells_width {c : List (Cut n)} (hc : c ∈ orderedCells n q D) :
    c.length = numCuts D.shape := by
  obtain ⟨p,_,k⟩ := List.mem_flatMap.mp hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp k
  rw [List.length_map]
  exact pairedCells_width _ _ ha

theorem orderedCells_count (n : Nat) (q : List Tint) (D : Layout (orderedType q)) :
    (orderedCells n q D).flatten.length = D.family.orders.length * partCount D.shape := by
  rw [List.length_flatten,List.map_congr_left (f:=List.length)
    (g:=fun _ => numCuts D.shape) (fun _ h => orderedCells_width h),
    List.map_const',List.sum_replicate_nat,orderedCells_length,Nat.mul_assoc,paired_factor]

theorem orderedCells_lower (n : Nat) (q : List Tint) (D : Layout (orderedType q)) :
    classCount q ≤ (orderedCells n q D).flatten.length := by
  rw [orderedCells_count,← (sortRoles q).classCount q]
  change classCount (orderedType q) ≤ _
  rw [classCount_perm D.profile]
  exact D.family.lower

theorem orderedCells_legal {c : List (Cut n)} (hc : c ∈ orderedCells n q D)
    {x : Cut n} (hx : x ∈ c) : Legal x := by
  obtain ⟨p,_,k⟩ := List.mem_flatMap.mp hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp k
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
  exact legal_decode _

theorem orderedCells_complete (D : Layout (orderedType q)) (x : Cut n) (hx : Legal x)
    (hq : (List.ofFn (encode x)).Perm q) : x ∈ (orderedCells n q D).flatten := by
  let r := sortRoles q
  let v : Word n := fun i => r.tof (encode x i)
  have h : (List.ofFn v).Perm D.shape.flatten := by
    have u := (hq.map r.tof).trans D.profile
    rw [List.map_ofFn] at u
    exact u
  obtain ⟨p,hp,hit⟩ := D.family.covers _ h
  have sl : D.shape.flatten.length = n := h.length_eq.symm.trans List.length_ofFn
  have valid : (List.range n).Perm p := by rw [←sl]; exact D.family.valid p hp
  obtain ⟨c,hc,hw⟩ := List.mem_flatten.mp (pairedCells_mem.mpr hit)
  refine List.mem_flatten.mpr ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨c,hc,rfl⟩⟩,
    List.mem_map.mpr ⟨_,hw,?_⟩⟩
  unfold restore
  rw [unorder_readOrder valid]
  simp only [v,r,Roles.left,decode_encode hx]

def sortedCover (n : Nat) (d : Design) : Cover (@Legal n) where
  groups := (histograms n).flatMap fun q => orderedCells n q (d q)
  legal := by
    intro c hc _ hx
    obtain ⟨q,_,k⟩ := List.mem_flatMap.mp hc
    exact orderedCells_legal k hx
  complete := by
    intro x hx
    let w := List.ofFn (encode x)
    have len : w.length = n := List.length_ofFn
    have hq : canonical w ∈ histograms n := len ▸ canonical_mem w
    obtain ⟨c,hc,hit⟩ := List.mem_flatten.mp
      (orderedCells_complete (d (canonical w)) x hx (canonical_perm w))
    exact List.mem_flatten.mpr ⟨c,List.mem_flatMap.mpr ⟨_,hq,hc⟩,hit⟩

theorem sortedCover_correct (d : Design) (β : Nat) (f g : Table n)
    (hf : Bounded β f) (hg : Bounded β g) :
    result β (Greedy.reportOnly β f g (sortedCover n d)) = reference f g :=
  (Greedy.convolution β f g (sortedCover n d) hf hg).eq_reference

/-- A common third argument in sorted coordinates. It need not be the
original output index. -/
theorem orderedCells_common {c : List (Cut n)} (hc : c ∈ orderedCells n q D)
    {x y : Cut n} (hx : x ∈ c) (hy : y ∈ c) (i : Fin n) :
    (sortRoles q).tof (encode x i) = 2 ↔ (sortRoles q).tof (encode y i) = 2 := by
  obtain ⟨p,_,k⟩ := List.mem_flatMap.mp hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp k
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  let mark := fun j : Tint => if j = 2 then (2 : Tint) else 0
  have eq : u.map mark = v.map mark := pairedCells_common _ a ha _ hu _ hv
  have h := congrArg (fun w : List Tint => w[p.idxOf i.val]?.getD (mark default)) eq
  simp only [List.getElem?_map,Option.getD_map] at h
  simp only [restore,encode_decode,Roles.right,unorder]
  unfold mark at h
  split at h <;> split at h <;> first | contradiction | (constructor <;> intro <;> first | assumption | contradiction)

theorem sortedCover_count (n : Nat) (d : Design) :
    (sortedCover n d).groups.flatten.length =
      ((histograms n).map (fun q => (d q).family.orders.length * partCount (d q).shape)).sum := by
  unfold sortedCover
  simp only
  induction histograms n with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons,List.flatten_append,List.length_append,
      orderedCells_count,ih,List.map_cons,List.sum_cons]

theorem sortedCover_lower (n : Nat) (d : Design) :
    3^n ≤ (sortedCover n d).groups.flatten.length := by
  rw [sortedCover_count,←classCount_sum]
  induction histograms n with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    have lower := orderedCells_lower n q (d q)
    rw [orderedCells_count] at lower
    exact Nat.add_le_add lower ih

end MSSC.Covering
