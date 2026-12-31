import MSSC.ChooseQuota
import MSSC.ChooseGroups

/-! When the allowed masks have prescribed Hamming weights on
disjoint slices, subtract the fixed bits from each quota. A uniform
rejection uses the same spare impossible quota as a base overflow. -/
namespace MSSC.Covering.Quota
open RAM.Flow

variable {n : Nat} {ps : List (Part n)} {A : Index n} {F : Fin n → Bool}
  {ts js : List (Index n)}

/-- Exact weights on the indicated slices of a complete mask. -/
def Layer (ps : List (Part n)) (v : Index n) : Prop :=
  ∀ p ∈ ps, p.positions.countP (bitsOf v) = p.quota

def layerParts (A : Index n) (F : Fin n → Bool) (ps : List (Part n)) (enabled : Bool) :=
  if enabled then freeParts A F ps else ps.map (Part.remaining A F) ++ [⟨[],1⟩]

theorem layerParts_coordinates (A : Index n) (F : Fin n → Bool) (ps : List (Part n))
    (enabled : Bool) : coordinates (layerParts A F ps enabled) = (coordinates ps).filter F := by
  cases enabled with
  | true => exact freeParts_coordinates A F ps
  | false => simp [layerParts,coordinates,List.flatMap_map,List.filter_flatMap,Part.remaining]

theorem layerParts_nodup (A : Index n) (F : Fin n → Bool) (enabled : Bool)
    (nd : (coordinates ps).Nodup) : (coordinates (layerParts A F ps enabled)).Nodup := by
  rw [layerParts_coordinates]
  exact List.filter_sublist.nodup nd

theorem layerParts_subset (A : Index n) (F : Fin n → Bool) (ps : List (Part n))
    (enabled : Bool) : ∀ i ∈ coordinates (layerParts A F ps enabled), F i = true := by
  rw [layerParts_coordinates]
  exact fun _ hi => (List.mem_filter.mp hi).2

theorem layerParts_length (A : Index n) (F : Fin n → Bool) (ps : List (Part n))
    (enabled : Bool) : (layerParts A F ps enabled).length ≤ ps.length + 1 := by
  cases enabled with
  | true => exact freeParts_length A F ps
  | false => simp [layerParts]

theorem layerParts_need (A : Index n) (F : Fin n → Bool) (enabled : Bool)
    (bound : ∀ p ∈ ps, p.quota ≤ n+1) :
    ∀ p ∈ (layerParts A F ps enabled).map Part.piece, p.need ≤ n+1 := by
  cases enabled with
  | true => exact freeParts_need A F bound
  | false =>
    rw [List.forall_mem_map,layerParts,ite_eq_right (by decide),List.forall_mem_append,
      List.forall_mem_map]
    exact ⟨fun p hp => Nat.le_trans (Nat.sub_le ..) (bound p hp),
      by simp [Part.piece]⟩

theorem layerParts_cells (A : Index n) (F : Fin n → Bool) (enabled : Bool)
    (nd : (coordinates ps).Nodup) :
    QuotaK.cells ((layerParts A F ps enabled).map Part.piece) ≤ 3*(ps.length+1)+n := by
  rw [QuotaK.cells,List.length_map]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (layerParts_length A F ps enabled))
    (parts_width_le (layerParts_nodup A F enabled nd))

theorem layerParts_price (A : Index n) (F : Fin n → Bool) (enabled : Bool)
    (nd : (coordinates ps).Nodup) :
    QuotaK.price ((layerParts A F ps enabled).map Part.piece) ≤ 16*n+14*(ps.length+1)+1 := by
  rw [QuotaK.price,List.length_map]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (parts_width_le (layerParts_nodup A F enabled nd)))
    (Nat.mul_le_mul_left _ (layerParts_length A F ps enabled))) 1

theorem realizes_layerParts (cover : ∀ i, F i = true → i ∈ coordinates ps)
    (off : ∀ i, F i = true → bitsOf A i = false) (enabled : Bool) (x : Index n) :
    Realizes (layerParts A F ps enabled) x ↔ Supported F x ∧ enabled = true ∧
      Layer ps (mask fun i => bitsOf A i || bitsOf x i) := by
  cases enabled with
  | false =>
    constructor
    · intro r
      have eq : 0 = 1 := r.2 ⟨[],1⟩ (by simp [layerParts])
      contradiction
    · rintro ⟨_,h,_⟩; contradiction
  | true =>
    have eq : bitsOf (mask fun i => bitsOf A i || bitsOf x i) =
        (fun i => bitsOf A i || bitsOf x i) := funext (fun i => mask_bit _ i)
    rw [Layer,eq,and_iff_right rfl]
    exact realizes_freeParts cover off x

variable (m : MapSpec n) (a : Mask.Addr m.bits) (g : Index n)

abbrev leftLayer (ps : List (Part n)) (enabled : Bool) :=
  layerParts (leftB m a g) (leftFree m a g) ps enabled

abbrev rightLayer (ps : List (Part n)) (enabled : Bool) :=
  layerParts (rightA m a g) (rightFree m a g) ps enabled

theorem leftLayer_clear (ps : List (Part n)) (enabled : Bool) :
    Clear true (leftA m a g) (leftB m a g) (leftLayer m a g ps enabled) :=
  left_clear m a g (layerParts_subset _ _ _ _)

theorem rightLayer_clear (ps : List (Part n)) (enabled : Bool) :
    Clear false (rightA m a g) (rightB m a g) (rightLayer m a g ps enabled) :=
  right_clear m a g (layerParts_subset _ _ _ _)

theorem leftLayer_nodup (enabled : Bool) (nd : (coordinates ps).Nodup) :
    (coordinates (leftLayer m a g ps enabled)).Nodup :=
  layerParts_nodup _ _ _ nd

theorem rightLayer_nodup (enabled : Bool) (nd : (coordinates ps).Nodup) :
    (coordinates (rightLayer m a g ps enabled)).Nodup :=
  layerParts_nodup _ _ _ nd

theorem leftLayer_spec (enabled : Bool)
    (cover : ∀ i, leftFree m a g i = true → i ∈ coordinates ps)
    (layer : ∀ T, T ∈ ts ↔ Layer ps T)
    (uniform : ∀ x, Supported (leftFree m a g) x →
      (moveLabel true (leftA m a g) (leftB m a g) x).2 ∈ ts →
      (m.valid (moveLabel true (leftA m a g) (leftB m a g) x).1 = true ↔ enabled = true))
    (x : Index n) :
    Realizes (leftLayer m a g ps enabled) x ↔ Supported (leftFree m a g) x ∧
      m.valid (moveLabel true (leftA m a g) (leftB m a g) x).1 = true ∧
      (moveLabel true (leftA m a g) (leftB m a g) x).2 ∈ ts := by
  have off (i : Fin n) (hi : leftFree m a g i = true) : bitsOf (leftB m a g) i = false :=
    (leftLayer_clear m a g ps enabled i (by
      rw [leftLayer,layerParts_coordinates]
      exact List.mem_filter.mpr ⟨cover i hi,hi⟩)).2 rfl
  rw [leftLayer,realizes_layerParts cover off]
  have mem := layer (moveLabel true (leftA m a g) (leftB m a g) x).2
  constructor
  · rintro ⟨s,e,t⟩
    have ht := mem.mpr t
    exact ⟨s,(uniform x s ht).mpr e,ht⟩
  · rintro ⟨s,v,ht⟩
    exact ⟨s,(uniform x s ht).mp v,mem.mp ht⟩

theorem rightLayer_spec (enabled : Bool)
    (cover : ∀ i, rightFree m a g i = true → i ∈ coordinates ps)
    (layer : ∀ J, J ∈ js ↔ Layer ps J)
    (uniform : ∀ x, Supported (rightFree m a g) x →
      (moveLabel false (rightA m a g) (rightB m a g) x).1 ∈ js →
      (¬m.fixed (moveLabel false (rightA m a g) (rightB m a g) x).1 a ↔ enabled = true))
    (x : Index n) :
    Realizes (rightLayer m a g ps enabled) x ↔ Supported (rightFree m a g) x ∧
      ¬m.fixed (moveLabel false (rightA m a g) (rightB m a g) x).1 a ∧
      (moveLabel false (rightA m a g) (rightB m a g) x).1 ∈ js := by
  have off (i : Fin n) (hi : rightFree m a g i = true) : bitsOf (rightA m a g) i = false :=
    (rightLayer_clear m a g ps enabled i (by
      rw [rightLayer,layerParts_coordinates]
      exact List.mem_filter.mpr ⟨cover i hi,hi⟩)).1
  rw [rightLayer,realizes_layerParts cover off]
  have mem := layer (moveLabel false (rightA m a g) (rightB m a g) x).1
  constructor
  · rintro ⟨s,e,t⟩
    have ht := mem.mpr t
    exact ⟨s,(uniform x s ht).mpr e,ht⟩
  · rintro ⟨s,v,ht⟩
    exact ⟨s,(uniform x s ht).mp v,mem.mp ht⟩

theorem leftLayer_perm (enabled : Bool) (nd : (coordinates ps).Nodup) (ht : ts.Nodup)
    (cover : ∀ i, leftFree m a g i = true → i ∈ coordinates ps)
    (layer : ∀ T, T ∈ ts ↔ Layer ps T)
    (uniform : ∀ x, Supported (leftFree m a g) x →
      (moveLabel true (leftA m a g) (leftB m a g) x).2 ∈ ts →
      (m.valid (moveLabel true (leftA m a g) (leftB m a g) x).1 = true ↔ enabled = true)) :
    (labels true (leftA m a g) (leftB m a g) (leftLayer m a g ps enabled)).Perm
      (Join.leftGroup m a ts g.val) :=
  left_perm m a g (leftLayer_nodup m a g enabled nd) ht (layerParts_subset _ _ _ _)
    (leftLayer_spec m a g enabled cover layer uniform)

theorem rightLayer_perm (enabled : Bool) (nd : (coordinates ps).Nodup) (hj : js.Nodup)
    (cover : ∀ i, rightFree m a g i = true → i ∈ coordinates ps)
    (layer : ∀ J, J ∈ js ↔ Layer ps J)
    (uniform : ∀ x, Supported (rightFree m a g) x →
      (moveLabel false (rightA m a g) (rightB m a g) x).1 ∈ js →
      (¬m.fixed (moveLabel false (rightA m a g) (rightB m a g) x).1 a ↔ enabled = true)) :
    (labels false (rightA m a g) (rightB m a g) (rightLayer m a g ps enabled)).Perm
      (Join.rightGroup m a js g.val) :=
  right_perm m a g (rightLayer_nodup m a g enabled nd) hj (layerParts_subset _ _ _ _)
    (rightLayer_spec m a g enabled cover layer uniform)

end MSSC.Covering.Quota
